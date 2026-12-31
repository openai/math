module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Heart
public import OAI.NumberTheory.Langlands.LatticeModifications.Union.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.ScalarAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.PerRead
import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Salary
import all OAI.NumberTheory.Langlands.LatticeModifications.Stern.Act

/-!
# Scalar equations on slit triangles

Supplement to `../API`.
Uses `ScalarAPI`, available by `../../Stern/ScalarClosure`.
`thin_slits` also uses `CommonHearts`, available by `../../Stern/HeartClosure`.
The uniformity in `slit_read` uses `PerRead` instead of `CommonHearts`. Also using `fires_seen` from `../../Stern/Act`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union

open ArithmeticIntersections Arith Supply Emission Solo KH _root_.Filter Moray Wall Filigree PIT Oriel _root_.CategoryTheory

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}
  [Serre.Available.{0}]

namespace Foyer

variable (s : Foyer P I) (c : Seal.Mode) (w : s.seed)

attribute [local instance] Place.Podium.minusQ

lemma hasScalar (a : ℝ) :
    ∃ z, ∀ e : Stern.Eyed s.U s.G s.m c w,
      e.seen.map z ≫ e.mark = e.mark ≫ e.Y.up.map (e.scalar (s.δ a)) := by
  obtain ⟨_, hd⟩ := Stern.exists_firing s.U s.G s.m w (s.δ a)
    (slit_compat s.wa s.m s.H a) fun _ X =>
      ⟨_, P.act.A.op.eval_tick (Cloud.normalize s.H) a X⟩
  exact ⟨_, fun e => Stern.fires_seen _ _ _ _ _ e hd⟩

/-- Realization of the depth-a scalar on the seed. -/
def scalar (a : ℝ) : s.ord c w ⟶ s.ord c w :=
  (s.hasScalar c w a).choose

/-- Read as claimed at every Eyed test (no width restriction). -/
lemma scalar_read (a : ℝ) (e : Stern.Eyed s.U s.G s.m c w) :
    e.seen.map (s.scalar c w a) ≫ e.mark = e.mark ≫ e.Y.up.map (e.scalar (s.δ a)) :=
  (s.hasScalar c w a).choose_spec e

lemma ticks (a : ℝ) :
    Stern.Ticks s.U s.G s.m c w (s.δ a) (s.scalar c w a) :=
  .of_forall fun _ e _ => s.scalar_read c w a e

namespace Quest

variable {s} [Fintype ι] {o : ι → Ribbon P.out S} (q : s.Quest o) [Stern.ScalarAPI]
include q

lemma scalarActive : Stern.ScalarActive s.U s.G s.m c w :=
  let ⟨_, _, h⟩ := q.lit; Stern.ScalarAPI.active h c w

variable {c w}

lemma eq_scalar {a z} (h : Stern.Ticks s.U s.G s.m c w (s.δ a) z) :
    z = s.scalar c w a :=
  (q.scalarActive c w).unique h (s.ticks ..)

variable (c w)

open scoped Ac

lemma scalar_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    s.scalar c w (a + b) = s.scalar c w a ≫ s.scalar c w b := by
  refine (q.eq_scalar ?_).symm
  refine .of_forall fun _ e _ => ?_
  erw [e.seen.map_comp, Category.assoc, s.scalar_read, ← Category.assoc, s.scalar_read,
    Category.assoc, ← e.Y.up.map_comp]
  suffices e.scalar (s.δ (a + b)) = e.scalar (s.δ a) ≫ₐ e.scalar (s.δ b) by rw [this]; rfl
  unfold Stern.Eyed.scalar
  rw [← ULPlan.map_seq]
  exact congrArg _ (funext fun _ => P.act.A.op.scalar_add _ ha hb _)

lemma scalar_zero : s.scalar c w 0 = 𝟙 _ := by
  refine (q.eq_scalar ?_).symm
  refine .of_forall fun _ e _ => ?_
  have h : e.scalar (s.δ 0) = 𝟙 e.vault := by
    refine Eq.trans ?_ (ULPlan.map_aid (step s.years s.U) e.vault)
    exact congrArg _ (funext fun _ => P.act.A.op.scalar_nonpos _ le_rfl _)
  erw [h, e.Y.up.map_id, Category.comp_id, e.seen.map_id, Category.id_comp]

variable {c w}

/-- Strengthens `Quest.add`: the triangle maps cover identity and scalar, respectively. -/
theorem slit_triangle {a b : ℝ} {y : ℚ} (hy : 0 ≤ y)
    (ha : 0 < a) (hb : 0 < b) (sum : a + b ≤ s.H)
    {X Y Z} {f : X ⟶ s.ord c w} {g : Y ⟶ s.ord c w} {h : Z ⟶ s.ord c w}
    (hf : s.Rune (Finset.univ.sup o) c w y a f)
    (hg : s.Rune (Finset.univ.sup o) c w y (a + b) g)
    (hh : s.Rune (Finset.univ.sup o) c w y b h) :
    ∃ (i : X ⟶ Y) (p : Y ⟶ Z), (s.V c).C.triCat.tri i p ∧
      i ≫ g = f ∧ p ≫ h = g ≫ s.scalar c w a := by
  have compat (u) : Compat s.station (s.δ u) :=
    .of_forall (slit_compat s.wa s.m s.H u)
  have ht := sub_nonneg.mpr sum
  have v := q.toPin.joint_visible hy Finset.univ
  obtain ⟨_, _, k, _, ⟨m, n⟩, l, _, tri, _, _, eq⟩ :=
    (q.scalarActive c w).step hg (compat b) (compat a) (s.ticks ..) (s.ticks ..)
      (q.toPin.slit_step v ht hb ha (by ring)) (q.toPin.slit_step v ht ha hb (by ring))
  have shift {u} (hu : 0 < u) :
      s.slit (Finset.univ.sup o) y (s.H - (a + b) + u) =
        (s.slit (Finset.univ.sup o) y (s.H - (a + b))).push (s.δ u) :=
    plateS_add s.wa s.m s.H ht hu.le _ _
  rw [← shift hb, show s.H - (a + b) + b = s.H - a by ring] at m
  rw [← shift ha, show s.H - (a + b) + a = s.H - b by ring] at n
  obtain ⟨i, hi⟩ := q.same m hf
  obtain ⟨j, hj⟩ := q.same n hh
  refine ⟨i.inv ≫ k, l ≫ j.hom, tri.of_iso i (.refl _) j, ?_, ?_⟩
  · rw [Category.assoc, hi, Iso.inv_hom_id_assoc]
  · rw [Category.assoc, ← hj, eq]

private lemma complement (hc : c.up) {y : ℚ} (hy : 0 ≤ y) {d} (hd : d ∈ Set.Ioo 0 s.H)
    {X Y} {f : X ⟶ s.ord c w} {g : Y ⟶ s.ord c w}
    (hf : s.Rune (Finset.univ.sup o) c w y s.H f)
    (hg : s.Rune (Finset.univ.sup o) c w y d g) :
    ∃ Z, ∃ (i : Y ⟶ X) (p : X ⟶ Z) (j : Z ⟶ X) (k : X ⟶ Y),
      (s.V c).C.triCat.tri i p ∧ (s.V c).C.triCat.tri j k ∧ i ≫ f = g ∧
      f ≫ s.scalar c w (s.H - d) = k ≫ g := by
  have hx := sub_pos.mpr hd.2
  obtain ⟨_, _, hh⟩ := q.record_exists hc w hy ⟨hx, sub_le_self _ hd.1.le⟩
  have eq : d + (s.H - d) = s.H := add_sub_cancel _ _
  have eq' : s.H - d + d = s.H := sub_add_cancel _ _
  have middle {u} (eu : u = s.H) : s.Rune (Finset.univ.sup o) c w y u f := eu ▸ hf
  obtain ⟨_, _, t, hgf, -⟩ := q.slit_triangle hy hd.1 hx eq.le hg (middle eq) hh
  obtain ⟨_, _, r, -, hz⟩ := q.slit_triangle hy hx hd.1 eq'.le hh (middle eq') hg
  exact ⟨_, _, _, _, _, t, r, hgf, hz.symm⟩

variable (c)

/-- Common prices (mode up). For any finite list of seeds, orders and records
at full width, we may read them all at the same price as narrow arrows.
This even gives narrowness through slits at that same price,
uniformly across all strictly smaller widths. -/
theorem thin_slits (ch : Stern.CommonHearts) {e : ℝ} (he : 0 < e) (hc : c.up) :
    ∃ l : Filter s.G.cone.tube, l.NeBot ∧
      ∀ ⦃w y X⦄ ⦃f : X ⟶ s.ord c w⦄, 0 ≤ y →
        s.Rune (Finset.univ.sup o) c w y s.H f →
        ∀ᶠ v : s.G.cone.tube in l,
          Stern.Thin ((s.V c).P.price v) (-e) e f ∧
          ∀ ⦃d Y⦄ ⦃g : Y ⟶ s.ord c w⦄, d ∈ Set.Ioo 0 s.H →
            s.Rune (Finset.univ.sup o) c w y d g →
            Stern.Thin ((s.V c).P.price v) (-e) e g := by
  obtain ⟨_, _, h⟩ := q.lit
  obtain ⟨l, hn, p⟩ := ch h c e he
  refine ⟨l, hn, ?_⟩
  intro w y X f hy hf
  filter_upwards [p hf] with v tf
  refine ⟨tf, ?_⟩
  intro d Y g hd hg
  obtain ⟨_, _, _, _, _, t, r, hgf, -⟩ := q.complement hc hy hd hf hg
  rw [← hgf]
  exact tf.slit t r

variable {c}

/-- Read uniformly in slit width. The same test that reads at full width
as requested also reads through every slit (any record). -/
theorem slit_read (pr : Stern.PerRead) (hc : c.up) {y : ℚ} (hy : 0 ≤ y)
    (e : Stern.Eyed s.U s.G s.m c w)
    {X} {f : X ⟶ s.ord c w}
    (hf : s.Rune (Finset.univ.sup o) c w y s.H f)
    (he : e.Shows (s.badge (Finset.univ.sup o) y) f)
    {d} (hd : d ∈ Set.Ioc 0 s.H)
    {Y} {g : Y ⟶ s.ord c w}
    (hg : s.Rune (Finset.univ.sup o) c w y d g) :
    e.Shows (s.slit (Finset.univ.sup o) y (s.H - d)) g := by
  rcases hd.2.eq_or_lt with rfl | h
  · rw [sub_self, s.slit_start]
    exact (((q.same hg hf).map e.seen).post e.mark).trans he
  obtain ⟨_, _, _, _, _, t, r, hgf, hz⟩ := q.complement hc hy ⟨hd.1, h⟩ hf hg
  obtain ⟨_, _, back⟩ := q.lit
  have compat : Compat s.station (s.δ (s.H - d)) :=
    .of_forall (slit_compat s.wa s.m s.H _)
  rw [← hgf]
  exact pr back e he compat (s.scalar_read c w _ e) t r (by rw [hgf, hz])

/-- On sufficiently high total widths, every test reads the records
as requested, *uniformly* in slit width and choice of record. -/
theorem uniform (pr : Stern.PerRead) (hc : c.up) (w : s.seed) {y : ℚ} (hy : 0 ≤ y) :
    ∀ᶠ x in upper s.G, ∀ e : Stern.Eyed s.U s.G s.m c w, e.qty = x →
      ∀ ⦃d⦄, d ∈ Set.Ioc 0 s.H → ∀ ⦃Y⦄ ⦃g : Y ⟶ s.ord c w⦄,
        s.Rune (Finset.univ.sup o) c w y d g →
          e.Shows (s.slit (Finset.univ.sup o) y (s.H - d)) g := by
  obtain ⟨_, _, h⟩ := q.record_full hc w hy
  exact ((s.rune_full ..).mp h).mono fun _ p e he _ hd _ _ => q.slit_read pr hc hy e h (p e he) hd

end Quest
end Foyer
end OAI.NumberTheory.Langlands.LatticeModifications.Union
