module

public import OAI.NumberTheory.Transcendence.Geo.Spectral.Tower

/-!
# Coherence by centers

Criterion to compute a limit of sites as the limit of their spaces of centers.
Assume:

* a tower of sites over a tower of spaces, with the same tip;
* projections of spaces are surjective, the tip is spectral, and opens from
  stages give a basis on the tip;
* every lift of a tip point to a chart at a stage is already realized over
  an open neighborhood from a later stage (see `Approximates`).

Then the site tower satisfies coherence; in particular this also applies
to just the tower of spaces.

Use opens with compact preimage at the tip as basis sheaves. This is an
alternative to the spectral limit approach in Geo/Spectral/Tower, and here
we need not prove spectrality of the projections, or even assume spectrality
at any finite stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TopTower

open TopologicalSpace Topology Sh

universe u
variable {I : Type*} [Preorder I] (T : TopTower.{0, 0} I)

/-- Surjective projections, basis, spectral limit space. -/
structure WellCentered : Prop where
  spectral : SpectralSpace T.tip
  surj (i : I) : Function.Surjective (T.proj i)
  basis (i : I) (p : T.tip) {s : Set T.tip} (hs : s ∈ 𝓝 p) :
    ∃ (j : I) (U : Opens (T.obj j)), i ≤ j ∧ T.proj j p ∈ U ∧
      T.proj j ⁻¹' (U : Set _) ⊆ s

/-- Site tower with a center map to the tower of spaces and tip fixed. -/
structure Centered where
  obj : I → Site.{u}
  step {i j : I} (h : i ≤ j) : Geom (obj j) (obj i)
  proj (i : I) : Geom (TopSite T.tip) (obj i)
  step_refl (i : I) : step (le_refl i) = Geom.id _
  step_trans {i j k : I} (h : i ≤ j) (h' : j ≤ k) :
    step (h.trans h') = (step h).comp (step h')
  step_proj {i j : I} (h : i ≤ j) : (step h).comp (proj j) = proj i
  center (i : I) : Geom (obj i) (TopSite (T.obj i))
  center_step {i j} (h : i ≤ j) (x) : center i (step h x) = T.step h (center j x)
  center_proj (i) (p) : center i (proj i p) = T.proj i p

namespace Centered
variable {T} (D : T.Centered) {i : I}

abbrev sh (U : Opens (T.obj i)) : Sh (D.obj i) :=
  ⟨_, (D.center i).over U⟩

/-- Approximation: lifts of a tip point to a chart can themselves be realized
from open sets at later stages. -/
def Approximates : Prop :=
  ∀ (i) (C : (D.obj i).Obj) (p : T.tip) (x : (D.obj i).ptOver C (D.proj i p)),
    ∃ (j : I) (h : i ≤ j) (U : Opens (T.obj j))
      (c : Piece (D.step h) ((D.obj i).yon C) (D.sh U))
      (y : D.sh U (D.proj j p)),
      c.total ⟨_, y⟩ = ⟨_, x⟩

abbrev tower : SiteTower I := {D with tip := TopSite T.tip}

end Centered

variable {T} {i j : I}
abbrev tipOpen (U : Opens (T.obj i)) : Opens T.tip := Opens.comap (T.proj i) U

lemma tipOpen_step (U : Opens (T.obj i)) (h : i ≤ j) :
    tipOpen (Opens.comap (T.step h) U) = tipOpen U := by ext; simp [tipOpen]

lemma tipOpen_reflect (L : T.WellCentered) (h : i ≤ j)
    {U : Opens (T.obj i)} {V : Opens (T.obj j)} (e : tipOpen V ≤ tipOpen U)
    {x : T.obj j} (hx : x ∈ V) : T.step h x ∈ U := by
  obtain ⟨p, rfl⟩ := L.surj j x
  rw [step_proj_apply]
  exact e (x := p) hx

variable [IsDirectedOrder I]

private lemma finite_refine (r : ∀ i, Opens (T.obj i) → Prop)
    (step : ∀ ⦃i j⦄ (h : i ≤ j) (U), r i U → r j (Opens.comap (T.step h) U))
    {s : Set T.tip} (hc : IsCompact s)
    (cov : ∀ p ∈ s, ∃ i U, r i U ∧ p ∈ tipOpen U)
    (a : I) :
    ∃ (b : I) (n : ℕ) (V : Fin n → Opens (T.obj b)), a ≤ b ∧
      (∀ l, r b (V l)) ∧ ∀ p ∈ s, ∃ l, p ∈ tipOpen (V l) := by
  choose i U hr hu using fun p : s => cov p p.prop
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover _ (fun p => (tipOpen (U p)).isOpen)
    (fun p hp => Set.mem_iUnion.mpr ⟨_, hu ⟨p, hp⟩⟩)
  have : Nonempty I := ⟨a⟩
  let e := (Fintype.equivFin t).symm
  obtain ⟨b, hb⟩ := ((t.finite_toSet.image i).insert a).bddAbove
  have he (l) : i (e l) ≤ b := hb (.inr ⟨_, (e l).prop, rfl⟩)
  refine ⟨b, _, _, hb (.inl rfl), fun l => step (he l) _ (hr (e l)), fun p hp => ?_⟩
  obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.mp (ht hp)
  obtain ⟨l, el⟩ := e.surjective ⟨q, hq⟩
  refine ⟨l, ?_⟩
  rw [tipOpen_step, el]
  exact h

private lemma basis_qc (L : T.WellCentered) (i : I) {O : Opens T.tip} {p} (hp : p ∈ O) :
    ∃ (j : I) (V : Opens (T.obj j)), i ≤ j ∧ IsCompact (tipOpen V : Set T.tip) ∧
      p ∈ tipOpen V ∧ tipOpen V ≤ O := by
  have := L.spectral
  obtain ⟨s, ⟨ho, hc⟩, hp, hs⟩ := PrespectralSpace.isTopologicalBasis.mem_nhds_iff.mp
    (O.isOpen.mem_nhds hp)
  obtain ⟨j, n, V, hij, hr, cov⟩ := finite_refine (fun _ U => (tipOpen U : Set T.tip) ⊆ s)
    (by intros; rwa [tipOpen_step]) hc (fun p hp => by
      obtain ⟨j, U, -, h, sub⟩ := L.basis i p (ho.mem_nhds hp)
      exact ⟨_, U, sub, h⟩) i
  have : s = (tipOpen (iSup V) : Set T.tip) := Set.Subset.antisymm
    (fun p hp => Opens.mem_iSup.mpr (cov p hp))
    (fun p hp => by obtain ⟨l, h⟩ := Opens.mem_iSup.mp hp; exact hr l h)
  subst s
  exact ⟨_, _, hij, hc, hp, hs⟩

namespace Centered

section
omit [IsDirectedOrder I]
variable (D : Centered.{u} T)

private lemma total_ext {U : Opens (T.obj i)} {x y : (D.sh U).Total} (e : x.1 = y.1) :
    x = y := by obtain ⟨_, ⟨_⟩⟩ := x; obtain ⟨_, ⟨_⟩⟩ := y; cases e; rfl

private lemma tip_mem {p : T.tip} {U : Opens (T.obj i)} (x : D.sh U (D.proj i p)) :
    p ∈ tipOpen U := show T.proj i p ∈ U by rw [← D.center_proj]; exact x.down

private def of_mem {p : T.tip} {U : Opens (T.obj i)} (x : p ∈ tipOpen U) :
    D.sh U (D.proj i p) := ⟨by rw [D.center_proj]; exact x⟩

private def stepPiece (L : T.WellCentered) (h : i ≤ j)
    {U : Opens (T.obj i)} {V : Opens (T.obj j)} (e : tipOpen V ≤ tipOpen U) :
    Piece (D.step h) (D.sh U) (D.sh V) := by
  refine ⟨fun x t => ⟨by rw [D.center_step]; exact tipOpen_reflect L h e t.down⟩, ?_⟩
  exact fun _ _ _ => TopSite.over_good ((D.center i).comp _) U _

private def fromOpen {W : Opens T.tip} {U : Opens (T.obj i)} (h : W ≤ tipOpen U) :
    Piece (D.proj i) (D.sh U) ((TopSite _).yon W) :=
  ⟨fun _ x => D.of_mem (h x.down), fun _ _ _ =>
    TopSite.over_good ((D.center i).comp _) U _⟩

/-- Agreement at a lift extends to an open neighborhood on the tip. -/
private lemma agree_open {h : i ≤ j} {C : Sh (D.obj i)} {W : Opens T.tip}
    {U : Opens (T.obj j)}
    (b : Piece (D.proj i) C ((TopSite _).yon W))
    (c : Piece (D.step h) C (D.sh U)) (p : T.tip)
    (x : (TopSite _).ptOver W p) (y : D.sh U (D.proj j p))
    (eqn : b.total ⟨p, x⟩ = c.total ⟨_, y⟩) :
    ∃ O : Opens T.tip, p ∈ O ∧ O ≤ W ∧ O ≤ tipOpen U ∧
      ∀ q ∈ O, ∀ z t, b.total ⟨q, z⟩ = c.total ⟨D.proj j q, t⟩ := by
  let V := W ⊓ tipOpen U
  let r : Piece (D.proj i) C ((TopSite _).yon V) :=
    D.step_proj h ▸ c.trans (D.fromOpen inf_le_right)
  have er (q z t) : r.total ⟨q, z⟩ = c.total ⟨D.proj j q, t⟩ := by
    cases t
    unfold r; rw [Piece.cast_total]
    rfl
  obtain ⟨hx⟩ := x
  have hp : p ∈ V := ⟨hx, D.tip_mem y⟩
  obtain ⟨O, z, k, -, e⟩ := ((D.proj i).pullSheets C.sheets).local_eq
    (b.map (((TopSite _).chart_good_id W).res (CategoryTheory.homOfLE (show V ≤ W from inf_le_left))))
    (r.map ((TopSite _).chart_good_id V))
    (p := p) ⟨hp⟩
    (by
      rw [← er p ⟨hp⟩] at eqn
      exact eq_of_heq (Sigma.mk.inj eqn).2)
  refine ⟨O, z.down, k.le.trans inf_le_left, k.le.trans inf_le_right, ?_⟩
  rintro q hq ⟨_⟩ t
  rw [← er q ⟨k.le hq⟩]
  exact congrArg _ (e q ⟨hq⟩)

private def basis (i) (F : Sh (D.obj i)) : Prop :=
  ∃ V, IsCompact (tipOpen V : Set T.tip) ∧ F = D.sh V

private structure N (U : Opens (T.obj i)) (j : I) : Type u where
  V : Opens (T.obj j)
  qc : IsCompact (tipOpen V : Set T.tip)
  sub : tipOpen V ≤ tipOpen U

private def subHom {U V : Opens (T.obj i)} (h : U ≤ V) : (D.sh U).Hom (D.sh V) :=
  ⟨fun _ x => ⟨h x.down⟩, fun _ _ _ => TopSite.over_good _ _ _⟩

private def toOpen {U : Opens (T.obj i)} {W : Opens T.tip} (h : tipOpen U ≤ W) :
    ((D.proj i).pullSh (D.sh U)).Hom ((TopSite _).yon W) :=
  ⟨fun _ x => ⟨h (D.tip_mem x)⟩, fun _ _ _ => TopSite.over_good (.id _) _ _⟩

private lemma step_step {k : I} (h : i ≤ j) (f : j ≤ k) (x) :
    D.step h (D.step f x) = D.step (h.trans f) x := by rw [D.step_trans h f]; rfl

end
variable (D : Centered.{u} T)

private lemma compact (L : T.WellCentered)
    (U : Opens (T.obj i)) (hc : IsCompact (tipOpen U : Set T.tip))
    {m} (hm : i ≤ m)
    (r : ∀ {j}, i ≤ j → N U j → Prop)
    (stable : ∀ ⦃j k⦄ (h : i ≤ j) (e : j ≤ k) (s : N U j) (t : N U k),
      tipOpen t.V ≤ tipOpen s.V → r h s → r (h.trans e) t)
    (cover : ∀ p ∈ tipOpen U, ∃ (j : I) (h : i ≤ j) (s : N U j), r h s ∧ p ∈ tipOpen s.V) :
    ∃ (j : I) (e : m ≤ j) (n : ℕ) (t : Fin n → N U j),
      (∀ l, r (hm.trans e) (t l)) ∧
      (∀ x, D.sh U (D.step (hm.trans e) x) → ∃ l, Nonempty (D.sh (t l).V x)) := by
  obtain ⟨j, n, V, e, hv, cov⟩ := finite_refine
    (fun j V => ∃ (h : i ≤ j) (s : N U j), r h s ∧ s.V = V)
    (by
      rintro j k f _ ⟨h, s, hr, rfl⟩
      refine ⟨_, ⟨_, by rw [tipOpen_step]; exact s.qc, by rw [tipOpen_step]; exact s.sub⟩,
        stable h f s _ (le_of_eq (tipOpen_step ..)) hr, rfl⟩) hc
    (fun p hp => by
      obtain ⟨j, h, s, hr, hs⟩ := cover p hp
      exact ⟨_, _, ⟨h, s, hr, rfl⟩, hs⟩) m
  choose _ t hr he using hv
  refine ⟨j, e, n, t, hr, fun x hx => ?_⟩
  obtain ⟨p, hp⟩ := L.surj j (D.center j x)
  have h : T.proj i p ∈ U := by
    rw [← T.step_proj_apply (hm.trans e), hp, ← D.center_step]
    exact hx.down
  obtain ⟨l, hl⟩ := cov p h
  exact ⟨l, ⟨⟨by rw [← hp, he]; exact hl⟩⟩⟩

theorem coherent (L : T.WellCentered) (A : D.Approximates) : D.tower.Coherent := by
  have := L.spectral
  refine ⟨D.basis, ?_, fun i => ⟨_, ⟨⊤, isCompact_univ, rfl⟩, fun _ =>
    ⟨⟨⟨⟨trivial⟩⟩, by rintro ⟨_⟩; rfl⟩⟩⟩⟩
  rintro i _ ⟨U, hc, rfl⟩
  refine ⟨{
    N := fun {j} _ => N U j
    V := fun s => D.sh s.V
    map := fun s => D.stepPiece L _ s.sub
    mem := fun s => ⟨_, s.qc, rfl⟩
    inter := ?_
    germ := ?_
    compact := ?_ }⟩
  · intro j h s t
    refine ⟨⟨s.V ⊓ t.V, QuasiSeparatedSpace.inter_isCompact _ _
      (tipOpen _).isOpen s.qc (tipOpen _).isOpen t.qc, fun _ h => s.sub h.1⟩,
      D.subHom inf_le_left, D.subHom inf_le_right, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    rintro x ⟨a⟩ ⟨b⟩ -
    exact ⟨⟨a, b⟩, ⟨rfl, rfl⟩, by rintro ⟨_⟩ -; rfl⟩
  · intro j h C W a b p x
    obtain ⟨k, f, V, c, y, e⟩ := A j C p (b.app p x)
    obtain ⟨O, hp, hw, hv, agree⟩ := D.agree_open b c p x y e.symm
    have sub : O ≤ tipOpen U := fun q hq => D.tip_mem
      (show D.sh U (D.proj i q) by
        rw [← D.step_proj h]
        exact a.app _ (b.app q ⟨hw hq⟩))
    obtain ⟨l, V', g, qc, hp', ho⟩ := basis_qc L k hp
    let c' : Piece (D.step (f.trans g)) ((D.obj j).yon C) (D.sh V') :=
      (D.step_trans f g).symm ▸ c.trans (D.stepPiece L g (ho.trans hv))
    refine ⟨l, f.trans g, ⟨V', qc, ho.trans sub⟩, c', D.toOpen (ho.trans hw),
      D.of_mem hp', fun z => D.total_ext (D.step_step h (f.trans g) z.1),
      ?_, by cases x; rfl⟩
    intro q z
    unfold c'
    rw [Piece.cast_total, Piece.trans_total, Function.comp_apply]
    have hq := ho (D.tip_mem z)
    exact (agree q hq _ (D.of_mem (hv hq))).trans (congrArg c.total
      (D.total_ext (congrArg (fun u => Geom.pt u q) (D.step_proj g).symm)))
  · intro m hm r stable cover
    obtain ⟨j, e, n, t, hr, cov⟩ := D.compact L U hc hm (@r)
      (fun {_ _} h f s t p => stable f s t (D.stepPiece L _ p)
        (fun z => D.total_ext (D.step_step h f z.1)))
      (fun p hp => by
        obtain ⟨j, h, s, y, hs, -⟩ := cover p (D.of_mem hp)
        exact ⟨_, h, s, hs, D.tip_mem y⟩)
    refine ⟨j, e, n, t, hr, fun p x => ?_⟩
    obtain ⟨l, ⟨y⟩⟩ := cov p x
    exact ⟨l, y, by cases x; rfl⟩

end Centered

theorem WellCentered.coherent (L : T.WellCentered) : T.siteTower.Coherent := by
  let D : T.Centered := { T.siteTower with
    center := fun _ => .id _
    center_step := fun _ _ => rfl
    center_proj := fun _ _ => rfl }
  refine D.coherent L ?_
  intro i U p x
  refine ⟨i, le_rfl, U, D.stepPiece L le_rfl (le_refl (tipOpen U)),
    x, D.total_ext ?_⟩
  exact congrArg (fun u => Geom.pt u p) (D.step_proj (le_refl i))

end OAI.NumberTheory.Transcendence.TopTower
