module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ClosureLattice
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.TensorIntertwining
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Metric

/-!
# Tensor on Hall

Extend by density, using the call estimates on good scrolls.
Adapts Schanuel.Presentation.TensorProduct. See also
PeriodBounds.Amplification.DirectedIsometries for related use of dense extensions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel
open Presentation ShiftedLattice Circuit OAI.Analysis

variable {ι : Type} {C : PriceSystem ι} {X Y Z : Safe C.mood}

@[elab_as_elim]
lemma Zone.induction₃ [Hot] {σ : Kind}
    {P : Zone σ C X → Zone σ C Y → Zone σ C Z → Prop}
    (x : Zone σ C X) (y : Zone σ C Y) (z : Zone σ C Z)
    (closed : IsClosed {p : Zone σ C X × Zone σ C Y × Zone σ C Z | P p.1 p.2.1 p.2.2})
    (valid : ∀ x y z, AmbientLattice.Valid σ x.val → AmbientLattice.Valid σ y.val → AmbientLattice.Valid σ z.val →
      P x y z) :
    P x y z :=
  (dense.prod (dense.prod dense)).induction (P := fun p => P p.1 p.2.1 p.2.2)
    (fun _ h => valid _ _ _ h.1 h.2.1 h.2.2) closed (x,y,z)

namespace OperatorBounds
variable [ClosureTheory]

private abbrev duo (C : PriceSystem ι) (X Y : Safe C.mood) : Set (Hall C X × Hall C Y) :=
  {x | x.val.Good} ×ˢ {y | y.val.Good}

private lemma raw_exists (t : duo C X Y) :
    ∃ z : Hall C (X ◇ Y), ∀ {p : Scroll C.mood X.bulk X} {q : Scroll C.mood Y.bulk Y},
      p.Good → q.Good → p.lat C = t.1.1.val → q.lat C = t.1.2.val →
      z.val = (p.pack q).lat C := by
  obtain ⟨⟨x,y⟩, ⟨p,hp,ex⟩,⟨q,hq,ey⟩⟩ := t
  have a := hp.accurate C hq
  refine ⟨Zone.ofSettled _ (.of_valid ((hp.pack hq).lat C) (a.same_pack ?_ ?_)),
    fun {p' q'} hp' hq' e f => ?_⟩
  · rw [ex]; exact x.same
  · rw [ey]; exact y.same
  · rw [Zone.val_ofSettled, Scroll.pack, Scroll.pack, Scroll.lat_rescale, Scroll.lat_rescale,
      a.congr (hp'.accurate C hq') (ex.trans e.symm) (ey.trans f.symm)]

private def raw (t : duo C X Y) : Hall C (X ◇ Y) := (raw_exists t).choose

private lemma raw_call (s t : duo C X Y) (a b : ℝ) :
    call (raw s) (raw t) (a+b) ≤ call s.1.1 t.1.1 a + call s.1.2 t.1.2 b := by
  obtain ⟨⟨p,hp,e⟩,⟨q,hq,f⟩⟩ := s.2
  obtain ⟨⟨p',hp',e'⟩,⟨q',hq',f'⟩⟩ := t.2
  rw [← liftH_le (H := OAI.Analysis.RealGerm C.ultra), map_add]
  simp only [Zone.liftH_call, raw]
  rw [(raw_exists s).choose_spec hp hq e f, (raw_exists t).choose_spec hp' hq' e' f',
    ← e, ← e', ← f, ← f']
  exact Scroll.call_pack_le p q (hp'.accurate C hq') a b

private lemma raw_lip : LipschitzWith 2 (raw (C := C) (X := X) (Y := Y)) := by
  refine .of_dist_le_mul fun s t => ?_
  let u : duo C X Y := ⟨(t.1.1,s.1.2),t.2.1,s.2.2⟩
  rw [NNReal.coe_ofNat, two_mul, Subtype.dist_eq, Prod.dist_eq]
  apply (dist_triangle _ (raw u) _).trans
  refine add_le_add (le_max_of_le_left ?_) (le_max_of_le_right ?_)
  · apply GHZ.dist_le_of_call
    · exact fun a => by simpa [u] using raw_call s u a 0
    · exact fun a => by simpa [u] using raw_call u s a 0
  · apply GHZ.dist_le_of_call
    · exact fun b => by simpa [u] using raw_call u t 0 b
    · exact fun b => by simpa [u] using raw_call t u 0 b

def bond (x : Hall C X) (y : Hall C Y) : Hall C (X ◇ Y) :=
  (Zone.dense.prod Zone.dense).extend raw (x,y)

@[fun_prop] lemma continuous_bond :
    Continuous (Function.uncurry (bond (C := C) (X := X) (Y := Y))) :=
  ((Zone.dense.prod Zone.dense).lipschitzWith_extend raw_lip).continuous

lemma val_bond {p : Scroll C.mood X.bulk X} {q : Scroll C.mood Y.bulk Y}
    {x : Hall C X} {y : Hall C Y}
    (hp : p.Good) (hq : q.Good) (ex : p.lat C = x.val) (ey : q.lat C = y.val) :
    (bond x y).val = (p.pack q).lat C := by
  let t : duo C X Y := ⟨(x,y),⟨_,hp,ex⟩,⟨_,hq,ey⟩⟩
  have : bond x y = raw t :=
    (Zone.dense.prod Zone.dense).extend_eq raw_lip.continuous t
  rw [this]; exact (raw_exists t).choose_spec hp hq ex ey

lemma vol_bond (x : Hall C X) (y : Hall C Y) :
    vol (bond x y) = vol x + vol y := by
  induction x,y using Zone.induction₂ with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | _ x y hx hy =>
    obtain ⟨p,hp,ex⟩ := hx
    obtain ⟨q,hq,ey⟩ := hy
    rw [← liftH_inj (H := OAI.Analysis.RealGerm C.ultra), map_add, Zone.liftH_vol, Zone.liftH_vol,
      Zone.liftH_vol, val_bond hp hq ex ey, (hp.accurate C hq).vol_pack, ex, ey]

lemma sup_bond (x y : Hall C X) (z : Hall C Y) :
    bond (x ⊔ y) z = bond x z ⊔ bond y z := by
  induction x,y,z using Zone.induction₃ with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | _ x y z hx hy hz =>
    obtain ⟨p,hp,ex⟩ := hx
    obtain ⟨r,hr,ey⟩ := hy
    obtain ⟨q,hq,ez⟩ := hz
    apply Zone.ext
    rw [Zone.val_sup, val_bond (hp.merge hr 1 .one) hq _ ez, val_bond hp hq ex ez,
      val_bond hr hq ey ez]
    · simp only [Scroll.pack, Scroll.lat_rescale]
      rw [Scroll.CompatibleFactors.sup_prod C (.good hp hq) (.good hr hq), AmbientLattice.rescale_sup]
    · rw [Scroll.lat_merge, AmbientLattice.merge_one, ex, ey, Zone.val_sup]

lemma inf_bond (x y : Hall C X) (z : Hall C Y) :
    bond (x ⊓ y) z = bond x z ⊓ bond y z := by
  induction x,y,z using Zone.induction₃ with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | _ x y z hx hy hz =>
    obtain ⟨p,hp,ex⟩ := hx
    obtain ⟨r,hr,ey⟩ := hy
    obtain ⟨q,hq,ez⟩ := hz
    apply Zone.ext
    rw [Zone.val_inf, val_bond (hp.guardAlong hr 1 .one) hq _ ez, val_bond hp hq ex ez,
      val_bond hr hq ey ez]
    · simp only [Scroll.pack, Scroll.lat_rescale]
      rw [Scroll.CompatibleFactors.inf_prod C (.good hp hq) (.good hr hq), AmbientLattice.rescale_inf]
    · rw [Scroll.lat_guardAlong, AmbientLattice.guardAlong_one, ex, ey, Zone.val_inf]

lemma shift_bond (x : Hall C X) (s : ℝ) (y : Hall C Y) :
    bond (shift x s) y = shift (bond x y) s := by
  induction x,y using Zone.induction₂ with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | _ x y hx hy =>
    obtain ⟨p,hp,ex⟩ := hx
    obtain ⟨q,hq,ey⟩ := hy
    apply Zone.ext
    rw [Zone.val_shift, val_bond (hp.shift s) hq _ ey, val_bond hp hq ex ey]
    · simp only [Scroll.pack, Scroll.lat_rescale]
      rw [Scroll.CompatibleFactors.shift_prod C (.good hp hq), AmbientLattice.rescale_shift]
    · rw [Scroll.lat_shift, ex, Zone.val_shift]

lemma bond_hallO (C : PriceSystem ι) (X Y : Safe C.mood) :
    bond (hallO C X) (hallO C Y) = hallO C (X ◇ Y) := by
  apply Zone.ext
  rw [val_bond (Scroll.good_origin ..) (Scroll.good_origin ..) rfl rfl]
  exact Scroll.pack_origin ..

end OperatorBounds
end OAI.NumberTheory.Transcendence.PeriodBounds
