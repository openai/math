module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Stride
import OAI.NumberTheory.Langlands.LatticeModifications.Support.Generic

/-!
# A generically finite transversal
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open Langlands.AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

/-- Dense charts in irreducible locally closed subsets. -/
class Sight (k : Type) [Field k] [BM (Space k)] : Prop where
  see {X : Space k} [Good X] {s : Set X.BasePts}
    (c : IsLocallyClosed s) (i : IsIrreducible s) :
    ∃ (Y : Space k) (_ : Good Y) (j : Y ⟶ X),
      Set.range (ptFn j) ⊆ s ∧
      s ⊆ closure (Set.range (ptFn j)) ∧
      Function.Injective (ptFn j) ∧
      IsIrreducible (Set.univ : Set Y.BasePts) ∧
      ∃ (C : Space k) (_ : Good C),
        IsIrreducible (Set.univ : Set C.BasePts) ∧ Thin (Set.univ : Set C.BasePts) 1 ∧
        ∃ (ι : Type) (_ : Finite ι) (f : ι → (Y ⟶ C)),
          Function.Injective (fun y => fun i => ptFn (f i) y)

namespace Play

variable {G : Space k} [Gr G] {H N : Subgroup G.BasePts}
variable {s t : Set X.BasePts}

open Filter

variable (a : Play G X)
variable [BM (Space k)] [Fog k] [Good X] [Good G]

omit [Good G] in
private lemma minimal (H : Subgroup G.BasePts)
    (c : IsLocallyClosed s) (i : IsIrreducible s) :
    ∃ D ⊆ s, IsLocallyClosed D ∧ IsIrreducible D ∧
      s ⊆ closure (a.sat H D) ∧
      ∀ B ⊆ D, s ⊆ closure (a.sat H B) → D ⊆ closure B := by
  obtain ⟨E, ⟨e, dense⟩, m⟩ :=
    descent.has_min {E | E ⊆ s ∧ s ⊆ closure (a.sat H E)}
      ⟨s, le_rfl, a.into.trans subset_closure⟩
  let D := s ∩ closure E
  have d : s ⊆ closure (a.sat H D) :=
    dense.trans (closure_mono (a.sat_mono (Set.subset_inter e subset_closure)))
  have key (B) (le : B ⊆ D) (q : s ⊆ closure (a.sat H B)) : D ⊆ closure B := by
    suffices p : closure E ⊆ closure B from Set.inter_subset_right.trans p
    exact of_not_not fun n =>
      m B ⟨le.trans Set.inter_subset_left, q⟩
        ⟨closure_minimal (le.trans Set.inter_subset_right) isClosed_closure, n⟩
  refine ⟨D, Set.inter_subset_left, c.inter isClosed_closure.isLocallyClosed, ⟨?_, ?_⟩, d, key⟩
  · obtain ⟨_, ⟨p, h, _⟩⟩ := closure_nonempty_iff.mp (i.1.mono d)
    exact ⟨_, h.2⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro u v cu cv h
  have split : s ⊆ closure (a.sat H (D ∩ u)) ∪ closure (a.sat H (D ∩ v)) := by
    rw [← closure_union]
    apply d.trans
    apply closure_mono
    rintro _ ⟨p, ⟨hp, hq⟩, rfl⟩
    exact (h hq).elim (fun hu => .inl ⟨p, ⟨hp, hq, hu⟩, rfl⟩)
      (fun hv => .inr ⟨p, ⟨hp, hq, hv⟩, rfl⟩)
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp i.2 _ _
      isClosed_closure isClosed_closure split with g|g
  · exact .inl ((key _ Set.inter_subset_left g).trans
      (closure_minimal Set.inter_subset_right cu))
  · exact .inr ((key _ Set.inter_subset_left g).trans
      (closure_minimal Set.inter_subset_right cv))

variable [Good Y]

private lemma few [Good Z]
    (h : Nice H) (s₀ : a.Stays H s) (i : IsIrreducible s)
    (j : Y ⟶ X) (inj : Function.Injective (ptFn j)) (le : Set.range (ptFn j) ⊆ s)
    (min : ∀ B ⊆ Set.range (ptFn j), s ⊆ closure (a.sat H B) →
      Set.range (ptFn j) ⊆ closure B)
    (iy : IsPreirreducible (Set.univ : Set Y.BasePts))
    (iz : IsIrreducible (Set.univ : Set Z.BasePts))
    (dz : Thin (Set.univ : Set Z.BasePts) 1)
    (f : Y ⟶ Z) :
    ∀ᶠ x in wide s, (ptFn f '' {y | x ∈ a.orbit H (ptFn j y)}).Finite := by
  by_cases single : ∃ z, ∀ y, ptFn f y = z
  · obtain ⟨z, q⟩ := single
    exact Eventually.of_forall fun _ =>
      (Set.finite_singleton z).subset (by rintro _ ⟨y, _, rfl⟩; exact q y)
  let r : Set (X ×ₛ Z).BasePts :=
    (fun p => duo (a.act p.1 (ptFn j p.2)) (ptFn f p.2)) ''
      cross (H : Set G.BasePts) Set.univ
  have cr : IsConstructible r :=
    ((a.move Pol.fst (Pol.snd.post j)).pair (Pol.snd.post f)).image
      (cross_lc h.lc isOpen_univ.isLocallyClosed)
  have lr : r ⊆ zone s Z := by
    rintro _ ⟨p, hp, rfl⟩
    exact s₀ _ hp.1 (le (Set.mem_range_self _))
  have ne z : ¬ s ⊆ closure {x | duo x z ∈ r} := by
    intro e
    let F := ptFn f ⁻¹' {z}
    have t : Set.range (ptFn j) ⊆ closure (ptFn j '' F) := by
      refine min _ (Set.image_subset_range ..) (e.trans (closure_mono ?_))
      rintro x ⟨p, hp, b⟩
      exact ⟨duo p.1 (ptFn j p.2), ⟨hp.1, p.2, congrArg Prod.snd b, rfl⟩, congrArg Prod.fst b⟩
    have cf : IsClosed F := isClosed_singleton.preimage (rat_app f)
    have b := wt_mono t
    rw [wt_closure, ← Set.image_univ] at b
    change wt (j.app '' _) ≤ wt (j.app '' _) at b
    rw [wt_inj j isOpen_univ.cstr inj.injOn, wt_inj j cf.cstr inj.injOn] at b
    have g := wt_dense iy (Set.subset_univ F) b
    rw [cf.closure_eq] at g
    exact single ⟨z, fun y => g (Set.mem_univ y)⟩
  filter_upwards [wide_finite_sections i iz dz cr lr ne] with x hx
  refine hx.subset ?_
  rintro _ ⟨y, ⟨g, hg, q⟩, rfl⟩
  exact ⟨duo g y, ⟨hg, trivial⟩, Prod.ext q rfl⟩

theorem sample [Sight k]
    (h : Nice H) (s₀ : a.Stays H s) (c : IsLocallyClosed s) (i : IsIrreducible s) :
    ∃ D ⊆ s, IsConstructible D ∧
      (∀ᶠ x in wide s, x ∈ a.sat H D ∧ {y ∈ D | x ∈ a.orbit H y}.Finite) := by
  obtain ⟨E, l, u, ie, dense, min⟩ := a.minimal H c i
  obtain ⟨W, gw, j, le, d, inj, iy, Z, gz, iz, dz, ι, _, f, hf⟩ := Sight.see u ie
  let D := Set.range (ptFn j)
  have cd : IsConstructible D := c_range j
  refine ⟨D, le.trans l, cd, ?_⟩
  have de : s ⊆ closure (a.sat H D) :=
    dense.trans (closure_minimal
      ((a.stable_sat (s := D)).closure.inward
        (d.trans (closure_mono a.into))) isClosed_closure)
  have mem : a.sat H D ∈ wide s :=
    dense_wide i.2 (a.sat_c h cd) (s₀.inward (le.trans l)) de
  have parts := fun r => a.few h s₀ i j inj (le.trans l)
    (fun B l d => le.trans (min B (l.trans le) d)) iy.2 iz dz (f r)
  filter_upwards [mem, eventually_all.mpr parts] with x hx g
  refine ⟨hx, ?_⟩
  let T : Set W.BasePts := {z | x ∈ a.orbit H (ptFn j z)}
  have small : T.Finite := by
    refine Set.Finite.of_finite_image ?_ hf.injOn
    refine (Set.Finite.pi' g).subset ?_
    rintro _ ⟨z, hz, rfl⟩ r
    exact ⟨z, hz, rfl⟩
  refine (small.image (ptFn j)).subset ?_
  rintro _ ⟨⟨y, rfl⟩, h⟩
  exact ⟨y, h, rfl⟩

/-- Equivariant stratification principle. -/
lemma strata (h : Nice H)
    (Z : Set X.BasePts) (P : Set X.BasePts → Prop)
    (empty : P ∅)
    (split : ∀ s ⊆ Z, IsLocallyClosed s → a.Stays H s →
      ∀ t, IsClosed t → a.Stays H t →
        P (s ∩ t) → P (s \ t) → P s)
    (piece : ∀ s ⊆ Z, IsLocallyClosed s → a.Stays H s → IsIrreducible s →
      ∃ u, IsOpen u ∧ a.Stays H u ∧ (s ∩ u).Nonempty ∧ P (s ∩ u))
    (s) (le : s ⊆ Z) (c : IsLocallyClosed s) (st : a.Stays H s) : P s := by
  induction s using (descent (X := X)).induction with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with e|n
    · rwa [e]
    suffices r : ∃ u, IsOpen u ∧ a.Stays H u ∧ (s ∩ u).Nonempty ∧ P (s ∩ u) by
      obtain ⟨u, o, j, ⟨x, xs, xu⟩, q⟩ := r
      refine split s le c st uᶜ o.isClosed_compl j.compl
        (ih _ (drop Set.inter_subset_left o.isClosed_compl Set.inter_subset_right
          (fun g => g xs xu))
          (Set.inter_subset_left.trans le)
          (c.inter o.isClosed_compl.isLocallyClosed) (st.inter j.compl)) ?_
      rwa [Set.sdiff_compl]
    by_cases i : IsPreirreducible s
    · exact piece s le c st ⟨n, i⟩
    rw [isPreirreducible_iff_isClosed_union_isClosed] at i
    push Not at i
    obtain ⟨l, r, L, R, u, nl, nr⟩ := i
    obtain ⟨x, xs, xl⟩ := Set.not_subset.mp nl
    have o := a.open_sat (H := H) L.isOpen_compl
    refine ⟨_, o, a.stable_sat, ⟨x, xs, a.into xl⟩,
      ih _ (drop Set.inter_subset_left R ?_ nr)
        (Set.inter_subset_left.trans le)
        (c.inter o.isLocallyClosed) (st.inter a.stable_sat)⟩
    rw [st.saturate]
    rintro _ ⟨⟨g, y⟩, ⟨hg, hy, ny⟩, rfl⟩
    have sub : a.orbit H y ⊆ s := by
      rintro _ ⟨k, hk, rfl⟩
      exact st _ hk hy
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp
        (a.orbit_pre h y) _ _ L R (sub.trans u) with t|t
    · exact (ny (t (a.own y))).elim
    · exact t ⟨g, hg, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Play

/-!
# Transversality for split steps
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open Langlands.AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

variable {A G : Space k} [Gr G] {H N : Subgroup G.BasePts}
variable {s t : Set X.BasePts}

namespace Stride

variable (r : Stride H N A) (a : Play G X)

variable [BM (Space k)]

/-- Slice through orbits. -/
structure Slice (s : Set X.BasePts) where
  lc : IsLocallyClosed s
  stable : a.Stays H s
  patch : Set X.BasePts
  le : patch ⊆ s
  lc' : IsLocallyClosed patch
  stay : a.Stays N patch
  d : ℕ
  cast : Casting d s (r.solutions a patch)

/-- Shift along chosen representative. -/
def push (z : (A ×ₛ X).BasePts) : X.BasePts :=
  a.act (r.lift z.1) z.2

omit [BM (Space k)] in
lemma push_pol : Pol Set.univ (r.push a) :=
  a.move (r.pol.comp .fst) .snd

variable [Fog k] [Good A]

open Filter

variable [Good X]

private lemma spread {d : ℕ} {u p : Set X.BasePts}
    (st : a.Stays H s) (o : IsOpen u) (stay : a.Stays N p)
    (c : Casting d (s ∩ u) (r.solutions a p)) :
    Casting d (s ∩ a.sat H u) (r.solutions a p) := by
  apply Casting.glue c.pos
  rintro _ ⟨_, ⟨⟨g, x⟩, ⟨hg, hx⟩, rfl⟩⟩
  let v := a.act g⁻¹ ⁻¹' u
  let t := (s ∩ a.sat H u) ∩ v
  have c' : Casting d t (fun y => r.solutions a p (a.act g⁻¹ y)) :=
    c.base (a.shift _) (fun _ h => ⟨st _ (H.inv_mem hg) h.1.1, h.2⟩)
  refine ⟨v, o.preimage (a.continuous _), ?_, c'.transport
    ((r.tr_pol hg).comp .snd) ?_⟩
  · change a.act g⁻¹ (a.act g x) ∈ u
    rwa [a.inv]
  · intro y _
    have h := r.transport a stay hg (a.act g⁻¹ y)
    rwa [a.inv'] at h

private lemma sliced {d : ℕ} {p : Set X.BasePts}
    (lc : IsLocallyClosed s) (st : a.Stays H s) (stay : a.Stays N p)
    (c : Casting d s (r.solutions a p)) :
    Nonempty (r.Slice a s) := by
  have q := c.member lc (Pol.const (r.q 1))
  have v := (q.congr (Q := (· ∈ p)) (fun x _ => r.contains a stay x)).lc lc
  refine ⟨⟨lc, st, s ∩ p, Set.inter_subset_left, v,
    (st.sub r.le).inter stay, d, c.transport Pol.snd ?_⟩⟩
  intro x hx
  have h : r.solutions a (s ∩ p) x = r.solutions a p x :=
    Set.ext fun u => and_iff_right (st _ (H.inv_mem (r.mem u)) hx)
  rw [h]
  exact Set.bijOn_id _

private lemma solutions_c (s₀ : IsLocallyClosed s) (ct : IsConstructible t) :
    IsConstructible (graph s (r.solutions a t)) :=
  (r.pull_pol a .fst .snd).pre_c (zone_lc s₀ _) ct

variable [Good G]

theorem slice [Sight k]
    (h : Nice H) (n : Nice N)
    (hull : Hullable A)
    (st : a.Stays H s) (lc : IsLocallyClosed s) (i : IsIrreducible s)
    (modest : ∀ x ∈ s, r.Modest a x) :
    ∃ U, IsOpen U ∧ a.Stays H U ∧ (s ∩ U).Nonempty ∧ Nonempty (r.Slice a (s ∩ U)) := by
  obtain ⟨D, le, c, hx⟩ := a.sample h st lc i
  let R := r.solutions a (a.sat N D)
  have alive : ∀ᶠ x in wide s, (R x).Finite ∧ (R x).Nonempty := by
    filter_upwards [hx] with x h
    unfold R
    rw [r.sat_solutions]
    refine ⟨h.2.biUnion (fun y hy => r.modest_fiber a (modest _ (le hy.1)) x), ?_⟩
    obtain ⟨⟨g, y⟩, ⟨hg, hy⟩, e⟩ := h.1
    exact ⟨_, Set.mem_iUnion₂.mpr
      ⟨y, ⟨hy, g, hg, e⟩, g, ⟨hg, e⟩, rfl⟩⟩
  obtain ⟨d, u, o, ⟨x, sx, ux⟩, cu⟩ := generic_cast hull lc i.1
    (r.solutions_c a lc (a.sat_c n c)) alive
  exact ⟨_, a.open_sat o, a.stable_sat, ⟨x, sx, a.into ux⟩,
    r.sliced a (lc.inter (a.open_sat o).isLocallyClosed)
      (st.inter a.stable_sat) a.stable_sat
      (r.spread a st o a.stable_sat cu)⟩

namespace Slice
variable {a r} (l : r.Slice a s)

omit [Good G] [Good X] [Good A] [Fog k] in
lemma maps : Set.MapsTo (r.push a) (cross Set.univ l.patch) s :=
  fun _ h => l.stable _ (r.mem _) (l.le h.2)

omit [Good G] in
lemma size :
    wt (Set.univ : Set A.BasePts) + wt l.patch ≤ wt s := by
  let t := cross (Set.univ : Set A.BasePts) l.patch
  let b := graph s (r.solutions a l.patch)
  have g : wt b ≤ wt s := by
    apply wt_part_finite (l.cast.lc l.lc).cstr (fun _ h => h.1)
    intro x hx
    have p : (r.solutions a l.patch x).Finite := Set.finite_of_ncard_ne_zero
      ((l.cast.count x hx).symm ▸ l.cast.pos.ne')
    exact p.subset (fun _ h => h.2)
  let f (z) := duo (r.push a z) z.1
  have le : f '' t ⊆ b := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨l.maps hz, ?_⟩
    change a.act _ (a.act (r.lift z.1) z.2) ∈ l.patch
    rw [a.inv]
    exact hz.2
  have inv : Function.LeftInverse (fun q => duo q.2 (r.pull a q.1 q.2)) f :=
    fun _ => Prod.ext rfl (a.inv ..)
  have e := ((r.push_pol a).sub.pair Pol.fst).wt_eq
    (cross_lc isOpen_univ.isLocallyClosed l.lc') inv.injective.injOn
  exact (wt_cross isOpen_univ.cstr l.lc'.cstr).symm.le.trans
    (e.ge.trans ((wt_mono le).trans g))

omit [Good G] in
lemma pushes :
    Casting l.d s (fun x => cross Set.univ l.patch ∩ r.push a ⁻¹' {x}) := by
  refine l.cast.transport (Pol.snd.pair (r.pull_pol a .fst .snd)) ?_
  intro x _
  refine ⟨fun u h => ⟨⟨trivial, h⟩, a.inv' ..⟩,
    fun _ _ _ _ e => congrArg Prod.fst e, ?_⟩
  rintro ⟨u, y⟩ ⟨⟨_, hy⟩, e⟩
  change a.act (r.lift u) y = x at e
  subst x
  refine ⟨u, ?_, Prod.ext rfl (a.inv ..)⟩
  change a.act (r.lift u)⁻¹ _ ∈ l.patch
  rwa [a.inv]

end Slice

omit [Good G] in
private lemma global_dim {f : X.BasePts → A.BasePts}
    (p : Pol Set.univ f) : wt (f '' s) ≤ wt s :=
  (wt_mono (Set.image_mono subset_closure)).trans
    ((p.sub.wt_le isClosed_closure.isLocallyClosed).trans_eq (wt_closure s))

include r in
lemma orbit_bound (n : Nice N)
    {m d : ℤ} (le : Thin (Set.univ : Set A.BasePts) d)
    {x} (bound : ↑m ≤ wt (a.orbit H x)) :
    ↑(m - d) ≤ wt (a.orbit N x) := by
  obtain ⟨t, e⟩ := wt_int (Set.nonempty_of_mem (a.own (H := N) x))
  have w := a.orbit_c n x
  rw [← a.sat_singleton, r.fibers_H a, a.sat_singleton] at bound
  have g : m ≤ d + t := by
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_add, ← e]
    exact bound.trans ((global_dim (r.push_pol a)).trans
      ((wt_cross isOpen_univ.cstr w).le.trans (add_le_add_left le _)))
  rw [e, WithBot.coe_le_coe]
  omega

include r in
lemma nice (i : IsPreirreducible (Set.univ : Set A.BasePts))
    (c : IsClosed (H : Set G.BasePts)) (n : Nice N) : Nice H := by
  let f (z : (A ×ₛ G).BasePts) := r.lift z.1 * z.2
  have e : (H : Set G.BasePts) = f '' cross Set.univ (N : Set G.BasePts) := by
    ext g; constructor
    · intro h
      exact ⟨duo (r.q g) _, ⟨trivial, (r.rel (r.mem _) h).mp (r.sectionQ _)⟩,
        mul_inv_cancel_left _ _⟩
    · rintro ⟨p, h, rfl⟩
      exact H.mul_mem (r.mem _) (r.le h.2)
  constructor
  · exact c
  · rw [e]
    exact (cross_preirreducible i n.pre).image _
      (((r.pol.comp .fst).mul .snd).continuous.continuousOn)

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Stride
