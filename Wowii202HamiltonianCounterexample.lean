module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace SimpleGraph

/-- The vertex connectivity of a finite graph: the minimum number of vertices whose removal
leaves a disconnected graph, with the complete-graph convention of $|V| - 1$.
Graphs with at most one vertex have vertex connectivity zero. -/
noncomputable def vertexConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  open scoped Classical in
  if Fintype.card V ≤ 1 then 0
  else sInf {k | ∃ S : Finset V, S.card = k ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard {α : Type*} (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

end SimpleGraph

namespace Wowii202HamiltonianCounterexample

open SimpleGraph

/-- Adjacency predicate for the 18-vertex counterexample to WOWII Conjecture 202.
Vertices 0..7 and 8..15 are two copies of the 8-cycle with chords (1,7)/(3,5) and (9,15)/(11,13);
vertex 16 joins 0 and 8; vertex 17 joins 4 and 12. -/
private def adjBool (u v : Fin 18) : Bool :=
  let a := u.val
  let b := v.val
  let p (x y : ℕ) : Bool := (a == x && b == y) || (a == y && b == x)
  p 0 1 || p 1 2 || p 2 3 || p 3 4 || p 4 5 || p 5 6 || p 6 7 || p 7 0 ||
  p 1 7 || p 3 5 ||
  p 8 9 || p 9 10 || p 10 11 || p 11 12 || p 12 13 || p 13 14 || p 14 15 || p 15 8 ||
  p 9 15 || p 11 13 ||
  p 0 16 || p 8 16 || p 4 17 || p 12 17

private def G18 : SimpleGraph (Fin 18) where
  Adj u v := adjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel G18.Adj := fun u v => inferInstanceAs (Decidable (adjBool u v = true))

/-- Reachability check after deleting an optional vertex `del` (none if `del = 18`). -/
private def reachStep (skip : ℕ) (S : Fin 18 → Bool) (v : Fin 18) : Bool :=
  if v.val == skip then false
  else S v || (List.finRange 18).any (fun u => S u && adjBool u v)

private def reachAfter (skip : ℕ) (start : Fin 18) : ℕ → (Fin 18 → Bool)
  | 0 => fun v => v == start
  | k + 1 => reachStep skip (reachAfter skip start k)

private lemma reachAfter_reachable {skip : ℕ} {start : Fin 18} (hs : start.val ≠ skip) :
    ∀ k (v : Fin 18), reachAfter skip start k v = true →
      ∃ hv : v.val ≠ skip,
        (G18.induce {w : Fin 18 | w.val ≠ skip}).Reachable ⟨start, hs⟩ ⟨v, hv⟩ := by
  intro k
  induction k with
  | zero =>
    intro v hv
    simp only [reachAfter, beq_iff_eq] at hv
    subst hv
    exact ⟨hs, SimpleGraph.Reachable.refl _⟩
  | succ k ih =>
    intro v hv
    simp only [reachAfter, reachStep] at hv
    by_cases hskip : v.val = skip
    · simp [hskip] at hv
    · have hbeq : (v.val == skip) = false := beq_false_of_ne hskip
      rw [hbeq] at hv
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hv
      rcases hv with hv_old | hv_any
      · exact ih v hv_old
      · rw [List.any_eq_true] at hv_any
        obtain ⟨u, -, hu⟩ := hv_any
        rw [Bool.and_eq_true] at hu
        obtain ⟨hu_skip, hreach⟩ := ih u hu.1
        refine ⟨hskip, hreach.trans (SimpleGraph.Adj.reachable ?_)⟩
        exact hu.2

private lemma g18_connected : G18.Connected := by
  have hall : ∀ v : Fin 18, reachAfter 18 0 18 v = true := by decide
  refine ⟨fun u v => ?_⟩
  have hu := reachAfter_reachable (skip := 18) (start := 0) (by decide) 18 u (hall u)
  have hv := reachAfter_reachable (skip := 18) (start := 0) (by decide) 18 v (hall v)
  obtain ⟨_, hru⟩ := hu
  obtain ⟨_, hrv⟩ := hv
  have lift : ∀ {a b : {w : Fin 18 | w.val ≠ 18}},
      (G18.induce {w : Fin 18 | w.val ≠ 18}).Reachable a b → G18.Reachable a.1 b.1 := by
    intro a b hab
    exact hab.map (SimpleGraph.Embedding.induce _).toHom
  exact (lift hru).symm.trans (lift hrv)

private lemma g18_delete_one_connected (x : Fin 18) :
    (G18.induce (({x} : Set (Fin 18))ᶜ)).Connected := by
  let s : Fin 18 := if x = 0 then 1 else 0
  have hs_ne : s.val ≠ x.val := by
    fin_cases x <;> decide
  have hall : ∀ v : Fin 18, v ≠ x → reachAfter x.val s 18 v = true := by
    revert x
    decide
  have : Nonempty {w : Fin 18 // w ∈ (({x} : Set (Fin 18))ᶜ)} :=
    ⟨⟨s, fun h => hs_ne (congrArg Fin.val (Set.mem_singleton_iff.mp h))⟩⟩
  refine ⟨fun u v => ?_⟩
  have hu_ne : u.1 ≠ x := fun h => u.2 (Set.mem_singleton_iff.mpr h)
  have hv_ne : v.1 ≠ x := fun h => v.2 (Set.mem_singleton_iff.mpr h)
  obtain ⟨_, hru⟩ := reachAfter_reachable (skip := x.val) (start := s) hs_ne 18 u.1 (hall u.1 hu_ne)
  obtain ⟨_, hrv⟩ := reachAfter_reachable (skip := x.val) (start := s) hs_ne 18 v.1 (hall v.1 hv_ne)
  have heq : {w : Fin 18 | w.val ≠ x.val} = (({x} : Set (Fin 18))ᶜ) := by
    ext w
    simp [Fin.ext_iff]
  let f : G18.induce {w : Fin 18 | w.val ≠ x.val} →g G18.induce (({x} : Set (Fin 18))ᶜ) :=
    { toFun := fun a => ⟨a.1, heq ▸ a.2⟩
      map_rel' := fun h => h }
  exact (hru.map f).symm.trans (hrv.map f)

private lemma g18_vertexConnectivity_ge_two : 2 ≤ G18.vertexConnectivity := by
  classical
  unfold SimpleGraph.vertexConnectivity
  have h18 : ¬ Fintype.card (Fin 18) ≤ 1 := by simp
  rw [ite_eq_right_iff.mpr (fun h => absurd h h18)]
  refine le_csInf ?_ ?_
  · refine ⟨17, Finset.univ.erase 0, ?_, Or.inr ?_⟩
    · simp
    · simp
  · rintro k ⟨S, rfl, hS⟩
    by_contra hlt
    push Not at hlt
    have h01 : S.card = 0 ∨ S.card = 1 := by omega
    rcases h01 with h0 | h1
    · rcases hS with hdisc | h17
      · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
        apply hdisc
        have : Nonempty {w : Fin 18 // w ∈ ((S : Set (Fin 18))ᶜ)} := ⟨⟨0, by simp [hSe]⟩⟩
        refine ⟨fun u v => ?_⟩
        obtain ⟨w⟩ := g18_connected u.1 v.1
        refine ⟨w.induce ((S : Set (Fin 18))ᶜ) fun z _ => by simp [hSe]⟩
      · simp at h17
        omega
    · rcases hS with hdisc | h17
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        apply hdisc
        rw [Finset.coe_singleton]
        exact g18_delete_one_connected x
      · simp at h17
        omega

/-- Boolean certificate that every vertex of G18 has no 3 pairwise non-adjacent neighbors. -/
private def checkNo3 : Bool :=
  (List.finRange 18).all fun v =>
    (List.finRange 18).all fun a =>
      if !adjBool v a then true
      else (List.finRange 18).all fun b =>
        if !adjBool v b || (a == b) then true
        else (List.finRange 18).all fun c =>
          if !adjBool v c || (a == c) || (b == c) then true
          else adjBool a b || adjBool a c || adjBool b c

/-- Every vertex of G18 has at most 2 pairwise non-adjacent neighbors. -/
private lemma g18_indepNeighbors_le_two (v : Fin 18) : indepNeighborsCard G18 v ≤ 2 := by
  have hno3 : ∀ a b c : Fin 18,
      adjBool v a = true → adjBool v b = true → adjBool v c = true →
      a ≠ b → a ≠ c → b ≠ c →
      adjBool a b = true ∨ adjBool a c = true ∨ adjBool b c = true := by
    intro a b c hva hvb hvc hab hac hbc
    have hchk : checkNo3 = true := by decide
    have h0 := (List.all_eq_true.mp hchk) v (List.mem_finRange v)
    have h1 := (List.all_eq_true.mp h0) a (List.mem_finRange a)
    simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := (List.all_eq_true.mp h1) b (List.mem_finRange b)
    have hab' : (a == b) = false := beq_false_of_ne hab
    simp only [hvb, hab', Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h2
    have h3 := (List.all_eq_true.mp h2) c (List.mem_finRange c)
    have hac' : (a == c) = false := beq_false_of_ne hac
    have hbc' : (b == c) = false := beq_false_of_ne hbc
    simp only [hvc, hac', hbc', Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h3
    simp only [Bool.or_eq_true] at h3
    rcases h3 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  classical
  unfold SimpleGraph.indepNeighborsCard SimpleGraph.indepNum
  refine csSup_le ?_ ?_
  · refine ⟨0, ∅, ?_⟩
    simp [SimpleGraph.isNIndepSet_iff]
  · rintro m ⟨s, hs⟩
    rw [SimpleGraph.isNIndepSet_iff] at hs
    rcases hs with ⟨hind, rfl⟩
    by_contra hgt
    push Not at hgt
    have h1 : 0 < s.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp h1
    have h2 : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb'⟩ := Finset.card_pos.mp h2
    have hba : b ≠ a := (Finset.mem_erase.mp hb').1
    have hb : b ∈ s := (Finset.mem_erase.mp hb').2
    have h3 : 0 < ((s.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]; omega
    obtain ⟨c, hc''⟩ := Finset.card_pos.mp h3
    have hcb : c ≠ b := (Finset.mem_erase.mp hc'').1
    have hc' : c ∈ s.erase a := (Finset.mem_erase.mp hc'').2
    have hca : c ≠ a := (Finset.mem_erase.mp hc').1
    have hc : c ∈ s := (Finset.mem_erase.mp hc').2
    have hab_val : a.1 ≠ b.1 := fun h => hba (Subtype.ext h).symm
    have hac_val : a.1 ≠ c.1 := fun h => hca (Subtype.ext h).symm
    have hbc_val : b.1 ≠ c.1 := fun h => hcb (Subtype.ext h).symm
    rcases hno3 a.1 b.1 c.1 a.2 b.2 c.2 hab_val hac_val hbc_val with hadj | hadj | hadj
    · exact hind ha hb (Ne.symm hba) hadj
    · exact hind ha hc (Ne.symm hca) hadj
    · exact hind hb hc (Ne.symm hcb) hadj

/-- Partition of `Fin 18` into the bridge set `M` (group 4) and 4 triangles (groups 0..3). -/
private def groupOf (v : Fin 18) : Fin 5 :=
  match v.val with
  | 0 | 1 | 7 => 0
  | 3 | 4 | 5 => 1
  | 8 | 9 | 15 => 2
  | 11 | 12 | 13 => 3
  | _ => 4

private lemma g18_edge_structure (u v : Fin 18) (h : G18.Adj u v) :
    (groupOf u = groupOf v ∧ groupOf u ≠ 4) ∨
    (groupOf u = 4 ∧ groupOf v ≠ 4) ∨
    (groupOf u ≠ 4 ∧ groupOf v = 4) := by
  revert u v h
  decide

private lemma g18_unique_bridge_neighbor (u v₁ v₂ : Fin 18)
    (hu : groupOf u ≠ 4) (h1 : G18.Adj u v₁) (h2 : G18.Adj u v₂)
    (hv1 : groupOf v₁ = 4) (hv2 : groupOf v₂ = 4) : v₁ = v₂ := by
  revert u v₁ v₂ hu h1 h2 hv1 hv2
  decide

private lemma walk_support_adj_getElem {u v : Fin 18} (p : G18.Walk u v) :
    ∀ (i : ℕ) (hi : i + 1 < p.support.length),
      G18.Adj (p.support[i]'(by omega)) (p.support[i + 1]'hi) := by
  induction p with
  | nil =>
    intro i hi
    simp at hi
  | @cons a b c hab q ih =>
    intro i hi
    cases i with
    | zero =>
      cases q with
      | nil => exact hab
      | cons _ _ => exact hab
    | succ j =>
      exact ih j (by simpa using hi)

private lemma g18_no_hamiltonian : ¬ ∃ a b : Fin 18, ∃ p : G18.Walk a b, p.IsHamiltonian := by
  classical
  rintro ⟨a, b, p, hp⟩
  have hnodup : p.support.Nodup := hp.isPath.support_nodup
  have hlen : p.support.length = 18 := by
    have h1 := hp.length_eq
    rw [SimpleGraph.Walk.length_support, h1, Fintype.card_fin]
  -- Build bijection idx : Fin 18 ≃ Fin 18 via p.support[i]
  let f : Fin 18 → Fin 18 := fun i => p.support[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff hnodup).mp hij
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, rfl⟩
  let eIdx : Fin 18 ≃ Fin 18 := Equiv.ofBijective f hf_bij
  have hadj_step : ∀ i : Fin 17, G18.Adj (f i.castSucc) (f i.succ) := by
    intro i
    exact walk_support_adj_getElem p i.val (by omega)
  -- Endpoint multiplicity e(v) ∈ {0, 1}
  let endMult (v : Fin 18) : ℕ :=
    (if eIdx.symm v = 0 then 1 else 0) + (if eIdx.symm v = 17 then 1 else 0)
  have hsum_end : ∑ v : Fin 18, endMult v = 2 := by
    have hsum1 : ∑ v : Fin 18, (if eIdx.symm v = 0 then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (eIdx 0)]
      · simp
      · intro v _ hv
        have : eIdx.symm v ≠ 0 := fun h => hv (by simpa using congrArg eIdx h)
        simp [this]
      · simp
    have hsum2 : ∑ v : Fin 18, (if eIdx.symm v = 17 then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (eIdx 17)]
      · simp
      · intro v _ hv
        have : eIdx.symm v ≠ 17 := fun h => hv (by simpa using congrArg eIdx h)
        simp [this]
      · simp
    calc
      ∑ v : Fin 18, endMult v
          = (∑ v : Fin 18, if eIdx.symm v = 0 then 1 else 0) +
            (∑ v : Fin 18, if eIdx.symm v = 17 then 1 else 0) := Finset.sum_add_distrib
      _ = 1 + 1 := by rw [hsum1, hsum2]
      _ = 2 := rfl
  -- Degree of vertex v in path p (number of steps i : Fin 17 touching v)
  let degP (v : Fin 18) : ℕ :=
    ∑ i : Fin 17, (if f i.castSucc = v then 1 else 0) +
    ∑ i : Fin 17, (if f i.succ = v then 1 else 0)
  have hdegP_eq : ∀ v : Fin 18, degP v + endMult v = 2 := by
    intro v
    let k : Fin 18 := eIdx.symm v
    have hfk : f k = v := eIdx.apply_symm_apply v
    have h1 : (∑ i : Fin 17, if f i.castSucc = v then 1 else 0) +
        (if k = 17 then 1 else 0) = 1 := by
      by_cases hk : k = 17
      · have hzero : ∑ i : Fin 17, (if f i.castSucc = v then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : f i.castSucc ≠ v := by
            intro h
            have hi : i.castSucc = k := hf_inj (h.trans hfk.symm)
            rw [hk] at hi
            have hval : i.val = 17 := congrArg Fin.val hi
            exact absurd hval (by omega)
          simp [hne]
        simp [hk, hzero]
      · let i0 : Fin 17 := ⟨k.val, by
          have : k.val ≠ 17 := fun h => hk (Fin.ext h)
          omega⟩
        have hcast : i0.castSucc = k := Fin.ext rfl
        have hsum : ∑ i : Fin 17, (if f i.castSucc = v then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single i0]
          · simp [hcast, hfk]
          · intro i _ hi
            have hne : f i.castSucc ≠ v := fun h =>
              hi (Fin.ext (by
                have hval : i.val = k.val := congrArg Fin.val (hf_inj (h.trans hfk.symm))
                simpa [i0] using hval))
            simp [hne]
          · simp
        simp [hk, hsum]
    have h2 : (∑ i : Fin 17, if f i.succ = v then 1 else 0) +
        (if k = 0 then 1 else 0) = 1 := by
      by_cases hk : k = 0
      · have hzero : ∑ i : Fin 17, (if f i.succ = v then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : f i.succ ≠ v := by
            intro h
            have hi : i.succ = k := hf_inj (h.trans hfk.symm)
            rw [hk] at hi
            have hval : i.val + 1 = 0 := congrArg Fin.val hi
            exact absurd hval (by omega)
          simp [hne]
        simp [hk, hzero]
      · let i0 : Fin 17 := ⟨k.val - 1, by
          have : k.val ≠ 0 := fun h => hk (Fin.ext h)
          omega⟩
        have hsucc : i0.succ = k := Fin.ext (by
          have : k.val ≠ 0 := fun h => hk (Fin.ext h)
          dsimp [i0]; omega)
        have hsum : ∑ i : Fin 17, (if f i.succ = v then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single i0]
          · simp [hsucc, hfk]
          · intro i _ hi
            have hne : f i.succ ≠ v := fun h =>
              hi (Fin.ext (by
                have hval : i.val + 1 = k.val := congrArg Fin.val (hf_inj (h.trans hfk.symm))
                have hk0 : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
                change i.val = k.val - 1
                omega))
            simp [hne]
          · simp
        simp [hk, hsum]
    dsimp only [degP, endMult, k] at h1 h2 ⊢
    omega
  -- Count crossing edges (between group 4 and a triangle group t < 4)
  let isCross (t : Fin 4) (i : Fin 17) : Bool :=
    (groupOf (f i.castSucc) == t.castSucc && groupOf (f i.succ) == 4) ||
    (groupOf (f i.castSucc) == 4 && groupOf (f i.succ) == t.castSucc)
  let isInt (t : Fin 4) (i : Fin 17) : Bool :=
    groupOf (f i.castSucc) == t.castSucc && groupOf (f i.succ) == t.castSucc
  let crossCnt (t : Fin 4) : ℕ := ∑ i : Fin 17, if isCross t i then 1 else 0
  let intCnt (t : Fin 4) : ℕ := ∑ i : Fin 17, if isInt t i then 1 else 0
  -- Each vertex u in triangle t has at most 1 crossing step incident to u
  have hcross_le_three : ∀ t : Fin 4, crossCnt t ≤ 3 := by
    intro t
    -- Map each crossing step to its endpoint in triangle t; it is injective!
    let crossSet : Finset (Fin 17) := Finset.univ.filter fun i => isCross t i = true
    let triVerts : Finset (Fin 18) := Finset.univ.filter fun v => groupOf v = t.castSucc
    have htri_card : triVerts.card = 3 := by
      fin_cases t <;> decide
    let endInTri (i : Fin 17) : Fin 18 :=
      if groupOf (f i.castSucc) = t.castSucc then f i.castSucc else f i.succ
    have hmaps : ∀ i ∈ crossSet, endInTri i ∈ triVerts := by
      intro i hi
      simp only [crossSet, Finset.mem_filter, Finset.mem_univ, true_and, isCross,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hi
      simp only [triVerts, Finset.mem_filter, Finset.mem_univ, true_and, endInTri]
      rcases hi with ⟨h1, _⟩ | ⟨h1, h2⟩
      · simp [h1]
      · have hne : groupOf (f i.castSucc) ≠ t.castSucc := by
          rw [h1]
          exact Fin.castSucc_ne_last t |>.symm
        simp [hne, h2]
    have hinj_cross : Set.InjOn endInTri crossSet := by
      intro i hi j hj hij
      have hi_mem : i ∈ crossSet := hi
      simp only [Finset.mem_coe, crossSet, Finset.mem_filter, Finset.mem_univ, true_and,
        isCross, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hi hj
      -- Both i and j are edges connecting endInTri i (in triangle t) to a vertex in group 4
      have hne4 : t.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last t
      -- Show the two unordered endpoints of step i and step j are identical, forcing i = j
      have hpair_i : ∃ m : Fin 18, groupOf m = 4 ∧
          ((f i.castSucc = endInTri i ∧ f i.succ = m) ∨
           (f i.castSucc = m ∧ f i.succ = endInTri i)) := by
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨f i.succ, h2, Or.inl ⟨by simp [endInTri, h1], rfl⟩⟩
        · exact ⟨f i.castSucc, h1, Or.inr ⟨rfl, by simp [endInTri, h1, hne4.symm]⟩⟩
      have hpair_j : ∃ m' : Fin 18, groupOf m' = 4 ∧
          ((f j.castSucc = endInTri i ∧ f j.succ = m') ∨
           (f j.castSucc = m' ∧ f j.succ = endInTri i)) := by
        rw [hij]
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨f j.succ, h2, Or.inl ⟨by simp [endInTri, h1], rfl⟩⟩
        · exact ⟨f j.castSucc, h1, Or.inr ⟨rfl, by simp [endInTri, h1, hne4.symm]⟩⟩
      obtain ⟨m, hm4, hpi⟩ := hpair_i
      obtain ⟨m', hm4', hpj⟩ := hpair_j
      have htri_u : groupOf (endInTri i) = t.castSucc :=
        (Finset.mem_filter.mp (hmaps i hi_mem)).2
      have hadj_m : G18.Adj (endInTri i) m := by
        rcases hpi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact hadj_step i
        · rw [← h1, ← h2]; exact (hadj_step i).symm
      have hadj_m' : G18.Adj (endInTri i) m' := by
        rcases hpj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; exact hadj_step j
        · rw [← h1, ← h2]; exact (hadj_step j).symm
      have hmm : m = m' := g18_unique_bridge_neighbor (endInTri i) m m'
        (by rw [htri_u]; exact hne4) hadj_m hadj_m' hm4 hm4'
      subst hmm
      rcases hpi with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hpj with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact Fin.castSucc_injective 17 (hf_inj (ha.trans hc.symm))
      · have h1 := hf_inj (ha.trans hd.symm)
        have h2 := hf_inj (hb.trans hc.symm)
        have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        simp at hv1 hv2
        omega
      · have h1 := hf_inj (ha.trans hd.symm)
        have h2 := hf_inj (hb.trans hc.symm)
        have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        simp at hv1 hv2
        omega
      · exact Fin.castSucc_injective 17 (hf_inj (ha.trans hc.symm))
    have hcard_le : crossSet.card ≤ triVerts.card :=
      Finset.card_le_card_of_injOn endInTri (fun i hi => hmaps i hi) hinj_cross
    have hcross_eq : crossCnt t = crossSet.card := by
      rw [Finset.card_filter]
    omega
  -- Degree-sum identity on each triangle t : Fin 4
  have htri_deg_sum : ∀ t : Fin 4,
      crossCnt t + 2 * intCnt t =
        ∑ v ∈ Finset.univ.filter (fun v : Fin 18 => groupOf v = t.castSucc), degP v := by
    intro t
    have hstep_id : ∀ i : Fin 17,
        (if isCross t i then 1 else 0) + 2 * (if isInt t i then 1 else 0) =
          (if groupOf (f i.castSucc) = t.castSucc then 1 else 0) +
          (if groupOf (f i.succ) = t.castSucc then 1 else 0) := by
      intro i
      have hst := g18_edge_structure (f i.castSucc) (f i.succ) (hadj_step i)
      have hne4 : t.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last t
      dsimp only [isCross, isInt]
      rcases hst with ⟨heq, hnot4⟩ | ⟨h4, hnot4⟩ | ⟨hnot4, h4⟩
      · by_cases ht : groupOf (f i.castSucc) = t.castSucc
        · have ht2 : groupOf (f i.succ) = t.castSucc := heq.symm.trans ht
          simp [ht, ht2, hne4]
        · have ht2 : groupOf (f i.succ) ≠ t.castSucc := fun h => ht (heq.trans h)
          simp [ht, ht2, hnot4]
      · by_cases ht : groupOf (f i.succ) = t.castSucc
        · simp [h4, ht, hne4.symm]
        · simp [h4, ht, hne4.symm]
      · by_cases ht : groupOf (f i.castSucc) = t.castSucc
        · simp [h4, ht, hne4.symm]
        · simp [h4, ht, hne4.symm]
    have hsum_step :
        crossCnt t + 2 * intCnt t =
          (∑ i : Fin 17, if groupOf (f i.castSucc) = t.castSucc then 1 else 0) +
          (∑ i : Fin 17, if groupOf (f i.succ) = t.castSucc then 1 else 0) := by
      calc
        crossCnt t + 2 * intCnt t
            = ∑ i : Fin 17, ((if isCross t i then 1 else 0) + 2 * (if isInt t i then 1 else 0)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = ∑ i : Fin 17, ((if groupOf (f i.castSucc) = t.castSucc then 1 else 0) +
              (if groupOf (f i.succ) = t.castSucc then 1 else 0)) :=
            Finset.sum_congr rfl fun i _ => hstep_id i
        _ = _ := Finset.sum_add_distrib
    rw [hsum_step]
    have hswap : ∀ g : Fin 17 → Fin 18,
        ∑ i : Fin 17, (if groupOf (g i) = t.castSucc then 1 else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin 18 => groupOf v = t.castSucc),
            ∑ i : Fin 17, (if g i = v then 1 else 0) := by
      intro g
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hg : groupOf (g i) = t.castSucc
      · rw [ite_eq_left_iff.mpr (fun h => absurd hg h)]
        rw [Finset.sum_eq_single (g i)]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (g i), hg⟩) hnot
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hg)]
        refine (Finset.sum_eq_zero fun v hv => ?_).symm
        have hvt : groupOf v = t.castSucc := (Finset.mem_filter.mp hv).2
        have hne : g i ≠ v := fun h => hg (h ▸ hvt)
        simp [hne]
    rw [hswap (fun i => f i.castSucc), hswap (fun i => f i.succ), ← Finset.sum_add_distrib]
  -- Hence crossCnt t ≤ 2 + ∑_{v ∈ T_t} endMult v
  have hcross_ub : ∀ t : Fin 4,
      crossCnt t ≤ 2 +
        ∑ v ∈ Finset.univ.filter (fun v : Fin 18 => groupOf v = t.castSucc), endMult v := by
    intro t
    set T := Finset.univ.filter (fun v : Fin 18 => groupOf v = t.castSucc)
    have hT_card : T.card = 3 := by fin_cases t <;> decide
    have hsum_deg_end : ∑ v ∈ T, degP v + ∑ v ∈ T, endMult v = 6 := by
      calc
        ∑ v ∈ T, degP v + ∑ v ∈ T, endMult v
            = ∑ v ∈ T, (degP v + endMult v) := Finset.sum_add_distrib.symm
        _ = ∑ _v ∈ T, 2 := Finset.sum_congr rfl fun v _ => hdegP_eq v
        _ = 6 := by simp [hT_card]
    have hrel : crossCnt t + 2 * intCnt t = ∑ v ∈ T, degP v := htri_deg_sum t
    have hle3 := hcross_le_three t
    omega
  -- Total crossing edges = ∑_{m ∈ M} degP m = 12 - ∑_{m ∈ M} endMult m
  have hbridge_deg_sum :
      ∑ t : Fin 4, crossCnt t =
        ∑ v ∈ Finset.univ.filter (fun v : Fin 18 => groupOf v = 4), degP v := by
    have hstep_bridge : ∀ i : Fin 17,
        (∑ t : Fin 4, if isCross t i then 1 else 0) =
          (if groupOf (f i.castSucc) = 4 then 1 else 0) +
          (if groupOf (f i.succ) = 4 then 1 else 0) := by
      intro i
      have hst := g18_edge_structure (f i.castSucc) (f i.succ) (hadj_step i)
      rcases hst with ⟨heq, hnot4⟩ | ⟨h4, hnot4⟩ | ⟨hnot4, h4⟩
      · have hnot4' : groupOf (f i.succ) ≠ 4 := by rw [← heq]; exact hnot4
        have hz : ∑ t : Fin 4, (if isCross t i then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          simp [isCross, hnot4, hnot4']
        simp [hnot4, hnot4', hz]
      · let t0 : Fin 4 := ⟨(groupOf (f i.succ)).val, by
          have hv : (groupOf (f i.succ)).val ≠ 4 := fun h => hnot4 (Fin.ext h)
          omega⟩
        have ht0 : t0.castSucc = groupOf (f i.succ) := Fin.ext rfl
        have hsum1 : ∑ t : Fin 4, (if isCross t i then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single t0]
          · simp [isCross, h4, ht0]
          · intro t _ hne
            have hne' : groupOf (f i.succ) ≠ t.castSucc := fun h =>
              hne (Fin.castSucc_injective 4 (ht0.trans h).symm)
            have ht4 : (4 : Fin 5) ≠ t.castSucc := (Fin.castSucc_ne_last t).symm
            simp [isCross, h4, hne', ht4]
          · simp
        simp [h4, hnot4, hsum1]
      · let t0 : Fin 4 := ⟨(groupOf (f i.castSucc)).val, by
          have hv : (groupOf (f i.castSucc)).val ≠ 4 := fun h => hnot4 (Fin.ext h)
          omega⟩
        have ht0 : t0.castSucc = groupOf (f i.castSucc) := Fin.ext rfl
        have hsum1 : ∑ t : Fin 4, (if isCross t i then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single t0]
          · simp [isCross, h4, ht0]
          · intro t _ hne
            have hne' : groupOf (f i.castSucc) ≠ t.castSucc := fun h =>
              hne (Fin.castSucc_injective 4 (ht0.trans h).symm)
            have ht4 : (4 : Fin 5) ≠ t.castSucc := (Fin.castSucc_ne_last t).symm
            simp [isCross, h4, hne', ht4]
          · simp
        simp [h4, hnot4, hsum1]
    have hsum_all :
        ∑ t : Fin 4, crossCnt t =
          (∑ i : Fin 17, if groupOf (f i.castSucc) = 4 then 1 else 0) +
          (∑ i : Fin 17, if groupOf (f i.succ) = 4 then 1 else 0) := by
      calc
        ∑ t : Fin 4, crossCnt t
            = ∑ i : Fin 17, ∑ t : Fin 4, (if isCross t i then 1 else 0) := Finset.sum_comm
        _ = ∑ i : Fin 17, ((if groupOf (f i.castSucc) = 4 then 1 else 0) +
              (if groupOf (f i.succ) = 4 then 1 else 0)) :=
            Finset.sum_congr rfl fun i _ => hstep_bridge i
        _ = _ := Finset.sum_add_distrib
    rw [hsum_all]
    have hswap : ∀ g : Fin 17 → Fin 18,
        ∑ i : Fin 17, (if groupOf (g i) = 4 then 1 else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin 18 => groupOf v = 4),
            ∑ i : Fin 17, (if g i = v then 1 else 0) := by
      intro g
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hg : groupOf (g i) = 4
      · rw [ite_eq_left_iff.mpr (fun h => absurd hg h)]
        rw [Finset.sum_eq_single (g i)]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (g i), hg⟩) hnot
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hg)]
        refine (Finset.sum_eq_zero fun v hv => ?_).symm
        have hv4 : groupOf v = 4 := (Finset.mem_filter.mp hv).2
        have hne : g i ≠ v := fun h => hg (h ▸ hv4)
        simp [hne]
    rw [hswap (fun i => f i.castSucc), hswap (fun i => f i.succ), ← Finset.sum_add_distrib]
  -- Final contradiction: 12 - e(M) ≤ 8 + ∑ e(T_t) => 4 ≤ e(V) = 2
  set M := Finset.univ.filter (fun v : Fin 18 => groupOf v = 4)
  have hM_card : M.card = 6 := by decide
  have hM_sum : ∑ v ∈ M, degP v + ∑ v ∈ M, endMult v = 12 := by
    calc
      ∑ v ∈ M, degP v + ∑ v ∈ M, endMult v
          = ∑ v ∈ M, (degP v + endMult v) := Finset.sum_add_distrib.symm
      _ = ∑ _v ∈ M, 2 := Finset.sum_congr rfl fun v _ => hdegP_eq v
      _ = 12 := by simp [hM_card]
  have hsum_ub : ∑ t : Fin 4, crossCnt t ≤
      8 + ∑ t : Fin 4, ∑ v ∈ Finset.univ.filter (fun v : Fin 18 => groupOf v = t.castSucc), endMult v := by
    calc
      ∑ t : Fin 4, crossCnt t
          ≤ ∑ t : Fin 4, (2 + ∑ v ∈ Finset.univ.filter (fun v : Fin 18 => groupOf v = t.castSucc), endMult v) :=
        Finset.sum_le_sum fun t _ => hcross_ub t
      _ = (∑ _t : Fin 4, 2) +
          ∑ t : Fin 4, ∑ v ∈ Finset.univ.filter (fun v : Fin 18 => groupOf v = t.castSucc), endMult v :=
        Finset.sum_add_distrib
      _ = 8 + _ := by simp
  have hpart_end :
      (∑ t : Fin 4, ∑ v ∈ Finset.univ.filter (fun v : Fin 18 => groupOf v = t.castSucc), endMult v) +
      ∑ v ∈ M, endMult v = ∑ v : Fin 18, endMult v := by
    have hfiber : ∑ g : Fin 5, ∑ v ∈ Finset.univ.filter (fun v : Fin 18 => groupOf v = g), endMult v =
        ∑ v : Fin 18, endMult v := by
      simpa using Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := groupOf) (fun _ _ => Finset.mem_univ _) endMult
    rw [Fin.sum_univ_castSucc] at hfiber
    exact hfiber
  omega

theorem main :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      Finset.univ.sup (fun v => indepNeighborsCard G v) ≤ G.vertexConnectivity →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro hall
  have hsup : Finset.univ.sup (fun v : Fin 18 => indepNeighborsCard G18 v) ≤ 2 :=
    Finset.sup_le fun v _ => g18_indepNeighbors_le_two v
  have hcond : Finset.univ.sup (fun v : Fin 18 => indepNeighborsCard G18 v) ≤
      G18.vertexConnectivity := hsup.trans g18_vertexConnectivity_ge_two
  exact g18_no_hamiltonian (hall (Fin 18) G18 g18_connected (by simp) hcond)

end Wowii202HamiltonianCounterexample
