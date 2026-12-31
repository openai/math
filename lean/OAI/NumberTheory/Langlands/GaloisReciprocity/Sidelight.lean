module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shunt
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Ceiling
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.Meter.Split
import OAI.NumberTheory.Langlands.RawPP.Hom.HomFinset
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Insets

A shunt under a ceiling creates a copy; checking this on one
wire of the shunt suffices. Masks realizing unary horizontal cuts
by coefficient cylinders therefore give insets. Together with cast
existence this proves the inset clause of World.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Arith
open scoped Ac

-- Term compatibility in a window under a natural inclusion:
-- evaluate on A then push to B = evaluate relatively in S
-- then read in B; given variables compatibility & ceiling range.
private theorem push_ceiling {C : Ac.{0}} [Abel C] {V : Mat → Type}
    (S : RawPP Mat) (A B : AF Mat C)
    (r : S.Hom B.pp)
    (f : ∀ {k}, V k → A.pp.pred k)
    (e : ∀ k, S.pred k)
    (g : ∀ {k}, V k → S.pred k)
    (j : ∀ k, Mor (A k) (B k))
    (nj : ∀ {k k'} (u : Mor k k'), A.map u ≫ₐ j k' = j k ≫ₐ B.map u)
    (hj : ∀ k, (j k).Monic)
    (ht : ∀ k, r (e k) = (j k).range)
    (hv : ∀ {k} (x : V k), (j k).push (f x) = r (g x))
    {k} (a : PPTerm V k) :
    (j k).push (a.eval f) = r (belowTerm e g a) := by
  induction a with
  | var => exact hv _
  | top => exact (Mor.push_top _).trans (ht _).symm
  | bot => exact (Mor.push_bot _).trans r.app_bot.symm
  | sup _ _ ha hb => rw [belowTerm, PPTerm.eval, Mor.push_sup, r.app_sup, ha, hb]
  | inf _ _ ha hb => rw [belowTerm, PPTerm.eval, (hj _).push_inf, r.app_inf, ha, hb]
  | map u a ha =>
    rw [belowTerm, PPTerm.eval, r.app_map, ← ha]
    change (j _).push ((A.map _).push _) = (B.map _).push _
    rw [← Mor.seq_push, nj, Mor.seq_push]
  | pre u a ha =>
    rw [belowTerm, PPTerm.eval, r.app_inf, r.app_pre, ht, ← ha, ← Mor.push_pull]
    change (j _).push ((A.map _).pull _) =
      (j _).push ((j _).pull ((B.map _).pull _))
    rw [← Mor.seq_pull, ← nj, Mor.seq_pull, (hj _).pull_push]

variable {L : ℝ} {F : Fixture L} {v : Venue F} {t : Terrain} {D : Desk t}

/-- An actual sub-tape exhibiting the ceiling as its range on slots. -/
structure Sidelight (b : Broadcast v D) (c : Ceiling D) where
  T : ETape v.B.P L
  valid : T.Valid
  j : Shunt T b.T
  range (X : t.Frame L) (w : ℝ) (k) :
    b.showAt.glyph (c.f k) X w = ((j.array k).line X w).range

namespace Sidelight

variable {b : Broadcast v D} {c : Ceiling D} (m : Sidelight b c)

def film : Film v c.roll t where
  T := m.T
  valid := m.valid
  g := {
    glyph := fun {k} x => (m.j.array k).glyph (b.showAt.glyph x.val)
    ink := fun p {k} x => (m.j.array k).ink (b.showAt.ink p x.val) }

theorem range_w (p X w) {g h} (le : g ≤ h) (k) :
    b.showAt.joint p (c.w p k) X w g h = ((m.j.array k).red p X w g h).range := by
  have e :
      b.showAt.joint p (c.w p k) X w g h =
      v.B.P.sp p g h _ (b.showAt.glyph (c.f k) X w) :=
    (b.laws.warm.for_ink p (c.s k)).zero trivial le
  rw [e, m.range, ← Mor.push_top, ← Shunt.sp (m.j.array k) b.valid.places,
    b.valid.places.sp_top trivial, Mor.push_top]

theorem low {k} (x : c.roll.V k) :
    (m.j.array k).Low (b.showAt.glyph x.val) := by
  intro X w
  rw [Shunt.glyph, Mor.push_pull, ← m.range]
  exact inf_eq_left.mpr ((b.showAt.generic X w).mono x.property)

theorem dark (p) {k} (x : c.roll.S k) :
    (m.j.array k).Dark (b.showAt.ink p x.val) := by
  intro i X w g h le
  rw [Shunt.ink, Mor.push_pull, ← m.range_w p X w le]
  have lt : D.read p i x.val ≤ c.w p k :=
    ((D.read p i).mono x.property).trans_eq (D.horizontal p i _)
  exact inf_eq_left.mpr ((b.showAt.localAt p X w g h).mono lt)

theorem hot [FitKit] [ETape.RankAPI] [ETape.DepthAPI] (hL : t.L ≤ L) : m.film.Hot := by
  have H := FitKit.array _ _ m.valid
  have G := FitKit.array _ _ b.valid
  exact {
    pure x := (m.low x).pure (b.laws.warm.pure _)
    cheap x := Shunt.cheap m.film.pos b.full.pos (H _) (G _) (b.laws.warm.cheap x.val)
    for_ink p _ x := (m.dark p x).for_ink b.valid.places (m.low (c.roll.sv x))
      (b.laws.warm.for_ink p x.val)
    flat := by
      intro p k x i X w g h _ le
      apply congrArg ((m.j.array k).red p X w g h).pull
      exact b.laws.warm.flat p x.val i trivial le
    backed x := (m.low (c.roll.hv x)).backed (H _) (G _) hL
      (b.laws.warm.pure _) (b.laws.warm.backed x.val)
  }

theorem gen {k} (a : PPTerm c.roll.V k) (X u) :
    rk (m.film.g.gen X u a) = rk (belowTerm c.f (·.val) a) * X.val.mass := by
  have e :
      ((m.j.array k).line X u).push (m.film.g.gen X u a) =
        b.showAt.glyph (belowTerm c.f (·.val) a) X u := by
    refine push_ceiling D.F (Bundle.genArrays (m.T.S X u)) (Bundle.genArrays (b.T.S X u))
      (b.showAt.generic X u) (m.film.g.generic X u) c.f (·.val)
      (fun k => (m.j.array k).line X u)
      ?_ (fun _ => Shunt.monic ..) (m.range X u) (fun x => m.low x X u) _
    intro k k' s
    rw [Shunt.line_array, Shunt.line_array]
    exact Bundle.genArrayHom_nat _ _ _ s
  erw [← (m.j.array k).rk_line X u, e, b.laws.rank, b.unit, one_mul]

theorem joint (p) {k} (a : PPTerm c.roll.Local k) (X u) {g h} (le : g ≤ h) :
    (v.B.P.place p.val).len (m.film.g.joint X u p g h a).obj =
      rk (belowTerm (c.w p) (c.pitched p) a) * ((h-g)*X.val.mass) := by
  have e :
      ((m.j.array k).red p X u g h).push (m.film.g.joint X u p g h a) =
        b.showAt.joint p (belowTerm (c.w p) (c.pitched p) a) X u g h := by
    refine push_ceiling (D.wheel p) ((v.B.P.place p).redArrays g h (m.T.S X u))
      ((v.B.P.place p).redArrays g h (b.T.S X u))
      (b.showAt.localAt p X u g h) (m.film.g.pitched X u p g h) (c.w p) (c.pitched p)
      (fun k => (m.j.array k).red p X u g h)
      ?_ (fun _ => Shunt.monoR ..) (m.range_w p X u le) (fun x => m.dark p x.2 x.1 X u le) _
    intro k k' s
    rw [Shunt.red_array, Shunt.red_array]
    exact Place.arrayHom_nat _ _ _ _ _ _ s
  erw [← (m.j.array k).len_red p X u g h, e, b.laws.length _ _ _ _ le, b.unit, one_mul]

/-- If a switch respects the ceiling, it also switches the intersection.
Use richness: specialization need not preserve meets with the ceiling
on the nose! -/
theorem switch_clip (r : D.Rich) {p i u y z}
    (h : D.Switch p i u y z)
    (e : c.s _ ⊓ u ⊔ c.s _ ⊓ y = c.s _) :
    D.Switch p i u y (c.clipF z).val := by
  have hc := D.switch_compl h
  apply r.switch hc
  intro q
  let a := q.lift.comp (D.read p i)
  change Meter.Binary (a u) (a y) (q.focus (z ⊓ D.sf (c.s _)))
  have g : q.focus (D.sf (c.s Mat.one)) = a (c.s _) := by
    rw [q.focus_sf, Ceiling.s, ← D.horizontal p i]; rfl
  rw [q.focus.app_inf, g]
  apply Meter.Binary.inf
  · exact q.switch h
  · rw [Meter.Binary, ← a.app_inf, ← a.app_inf, ← a.app_sup, e]
  · constructor
    · rw [disjoint_iff, ← a.app_inf, hc.inf_eq_bot, a.app_bot]
    · rw [codisjoint_iff, ← a.app_sup, hc.sup_eq_top, a.app_top]

theorem copy [FitKit] [ETape.RankAPI] [ETape.DepthAPI] (hL : t.L ≤ L) (r : D.Rich) :
    c.Copy m.film where
  hot := m.hot hL
  gen := m.gen
  joint := m.joint
  clip := by
    intro p i u y z h e X w a d _ le
    have pull (u : D.S.Single) :
        m.film.g.ink p (c.clipS u) i X w a d =
        ((m.j.array Mat.one).red p X w a d).pull (b.showAt.ink p u i X w a d) := by
      let g := b.showAt.localAt p X w a d
      have ran : g (D.read p i (c.s Mat.one)) = ((m.j.array Mat.one).red p X w a d).range := by
        rw [Ceiling.s, D.horizontal]
        exact m.range_w p X w le _
      change ((m.j.array Mat.one).red p X w a d).pull
        (g (D.read p i (u ⊓ c.s _))) = _
      erw [(D.read p i).app_inf, g.app_inf, ran, Mor.pull_inf, Mor.pull_range, inf_top_eq]
      rfl
    dsimp only
    rw [pull, pull]
    apply ((m.j.array Mat.one).monoR p X w a d).push_injective
    erw [Mor.push_sup, Mor.push_inf_pull, Mor.push_inf_pull,
      Shunt.sp _ b.valid.places, m.low (c.clipF z)]
    exact b.laws.switch (switch_clip r h e) trivial le

open Mat

private theorem columns {C : Ac.{0}} [Abel C] (A B : AF Mat C)
    (g : Mor (A Mat.one) (B Mat.one)) (k : Mat) :
    (Finset.univ.sup fun i : Idx k => (B.map (iota i)).push g.range) =
      (Mat.liftStrict A B g k).range := by
  rw [liftStrict_eq_lift]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rw [← Mor.range_seq, ← iota_lift A B]
    exact Mor.range_seq_le _ _
  · rw [← Sb.ker_proj (Finset.univ.sup _), Mor.range_le_ker_iff]
    apply ext_iota
    intro i
    rw [Mor.seq_zero, ← Mor.seq_assoc, iota_lift, ← Mor.range_le_ker_iff,
      Sb.ker_proj, Mor.range_seq]
    exact Finset.le_sup (f := fun i => (B.map (iota i)).push g.range) (Finset.mem_univ i)

theorem from_unary [FitKit] [ETape.RankAPI] [ETape.DepthAPI]
    {l : League F t} (hl : l.OnAir) (hv : l.Member v) (r : D.Rich)
    (b : Broadcast v D)
    {T : ETape v.B.P L} (valid : T.Valid) (j : Shunt T b.T)
    (x : D.H.Single)
    (ran : ∀ X w, b.showAt.glyph (D.hf x) X w = (j.line X w).range) :
    ∃ (E : l.campus.Kiosk) (i : E.Inset D), i.top = x := by
  let c : Ceiling D :=
    ⟨fun k => Finset.univ.sup fun i : Idx k => D.H.map (iota i) x⟩
  have e : c.h Mat.one = x := by
    have hi (i : Idx Mat.one) : iota i = aid _ :=
      Mat.ext fun a b => by rw [Subsingleton.elim i b, get_iota, get_aid]
    dsimp only [c]
    simp_rw [hi, D.H.map_aid]
    rw [Finset.sup_const Finset.univ_nonempty]
  have : Nonempty (Sidelight b c) := by
    refine ⟨T, valid, j, ?_⟩
    intro X w k
    let a := (b.showAt.generic X w).comp D.hf.toHom
    have r : a x = (j.line X w).range := ran X w
    change a (Finset.univ.sup _) = _
    rw [Shunt.line_array, a.app_finset_sup]
    simp_rw [a.app_map, r]
    exact columns (T.S X w).genArrays (b.T.S X w).genArrays (j.line X w) k
  obtain ⟨m⟩ := this
  obtain ⟨E, i, h⟩ := (m.copy hl.le r).inset hl hv
  exact ⟨E, i, h.trans e⟩

end Sidelight
end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Insets exist
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Arith
open scoped Ac

variable {L : ℝ}

namespace Shunt

open CategoryTheory.Langlands

variable {R : Arith} {P : PrimePlaces R} (T : ETape P L)
variable (A K : R.Bundle) (f : Mor A.obj K.obj)

theorem slot_sat (h : f.SatMono) (B : R.Bundle) :
    (f ▷ₐ B.obj).SatMono := by
  refine ⟨(R.exact_right B.obj).map_monic h.monic, ?_⟩
  rw [Mor.range_tensor, Mor.range_aid]
  apply isBundle_quot_tensor _ _ h.bundle
  rw [← Mor.ker_zero B.obj B.obj]
  exact R.isBundle_quot_ker _

private theorem square {Y Z W : R.C} (g : Mor (Y ⊗ₒ W) (Z ⊗ₒ W)) :
    ((f ▷ₐ Y) ▷ₐ W) ≫ₐ (tAssoc ..).hom ≫ₐ K.obj ◁ₐ g ≫ₐ (tAssoc ..).inv =
      ((tAssoc ..).hom ≫ₐ A.obj ◁ₐ g ≫ₐ (tAssoc ..).inv) ≫ₐ ((f ▷ₐ Z) ▷ₐ W) := by
  have e : (f ▷ₐ (Z ⊗ₒ W)) ≫ₐ (tAssoc ..).inv =
      (tAssoc ..).inv ≫ₐ ((f ▷ₐ Z) ▷ₐ W) := by
    simpa using tAssoc_inv_nat f (aid Z) (aid W)
  rw [← Mor.seq_assoc, tAssoc_nat₁, Mor.seq_assoc, ← Mor.seq_assoc (f ▷ₐ _),
    wr_seq_wl, ← wl_seq_wr]
  simp only [Mor.seq_assoc, e]

private def coefficient (h : f.SatMono) : Shunt (T.amplify A) (T.amplify K) where
  slot X w := f ▷ₐ (T.S X w).obj
  tape w := f ▷ₐ (T.T w).obj
  ev _ _ := (wr_seq_wl ..).trans (wl_seq_wr ..).symm
  rad _ _ _ _ := (wr_seq_wl ..).trans (wl_seq_wr ..).symm
  res _ _ _ := (wr_seq_wl ..).trans (wl_seq_wr ..).symm
  cross p X Y w a b := square A K f (T.cross p X Y w a b)
  monic X w := (Bundle.monic_map_iff _ _ _).mpr (slot_sat A K f h (T.S X w)).monic
  monoR _ X w _ _ := (slot_sat A K f h (T.S X w)).reduce_monic ..

end Shunt

variable {t : Terrain} {F : Fixture L} {v : Venue F} {l : League F t}

theorem Mask.inset [FitKit] [ETape.RankAPI] [ETape.DepthAPI]
    {D : Desk t} (m : Mask v D)
    (hl : l.OnAir) (hv : l.Member v) (r : D.Rich)
    (x : D.H.Single) (hx : 0 < rk x) :
    ∃ (E : l.campus.Kiosk) (i : E.Inset D), i.top = x := by
  obtain ⟨z, cz, hz⟩ := m.horizontal x
  have u : (m.T.amplify m.K).mult = 1 := by
    change m.K.rank * m.T.mult = 1
    rw [m.unit, m.rank, mul_one]
  let b : Broadcast v D := ⟨_, m.s, m.valid_amp, u, m.laws⟩
  let A := cz.asRat.subbundle
  have n : A.Neutral := Bundle.neutral_subbundle_of_clear m.neutral _ cz
  have pos : 0 < A.rank := by
    change 0 < rk z
    by_contra! h
    have e : z = ⊥ := (eq_of_le_of_rk_ge bot_le (by rw [Sb.rk_bot]; exact h)).symm
    obtain ⟨X, mX, _⟩ := frame_of_mass hl.le zero_lt_one
    have g := m.laws.rank (D.hf x) X 0
    erw [u, mX, D.hf.rk_app, hz, e, AF.sub_bot, Sb.rk_bot, one_mul, mul_one] at g
    exact hx.ne g
  let f : Mor A.obj m.K.obj := (m.K.sat z).incl
  have sf : f.SatMono := by
    refine ⟨Sb.incl_monic _, ?_⟩
    unfold f; erw [Sb.range_incl]
    exact cz.asRat.isSat.2
  apply Sidelight.from_unary hl hv r b (Flow.valid_scale n pos m.valid)
    (Shunt.coefficient m.T A m.K f sf)
  intro X w
  let B := m.T.S X w
  change m.s.glyph (D.hf x) X w =
    ((A.tensor B).map (m.K.tensor B) (f ⊗ₐ aid B.obj)).range
  have g : A.map m.K f = z.incl := cz.asRat.subbundle_map
  erw [hz, Bundle.map_tensor, g, Bundle.map_aid]
  rfl

theorem League.OnAir.inset [FitKit] [ETape.RankAPI] [ETape.DepthAPI] [HarmonicsAPI]
    (hl : l.OnAir) (reg : l.campus.Regular)
    (D : l.campus.Kiosk) (x : D.H.Single) (hx : 0 < rk x) :
    ∃ (E : l.campus.Kiosk) (i : E.Inset D), i.top = x := by
  obtain ⟨v, hv, b, _⟩ := Broadcast.exists_firm D
  obtain ⟨k⟩ := HarmonicsAPI.exists_harmonics v t hl.wide
  obtain ⟨m⟩ := k.mask b (League.spokes D)
  exact m.inset hl hv (reg.rich D) x hx
end OAI.NumberTheory.Langlands.GaloisReciprocity
