/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Lift
public import OAI.NumberTheory.RankCircuits.WFlags.Dye

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Arena HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κC' : HX.Sig G} {C' : HX G κC'} {X : C.Obj} {Y : C'.Obj}

/-- Homothetic specialization in true volume units. -/
structure Proportional (u : CutMap X Y) : Prop where
  src : X.volumeUnit = X.dim
  tgt : Y.volumeUnit = Y.dim
  scale : ∃ k, u.Homothetic k

namespace Proportional
variable {u : CutMap X Y} (h : Proportional u)
include h

lemma ntr (A : X.Flag) : (u.map A).ntr = A.ntr := by
  obtain ⟨k,g⟩ := h.scale
  rw [Flag.ntr_eq,Flag.ntr_eq,g.tr]
  apply (div_eq_div_iff Y.volumeUnit_pos.ne' X.volumeUnit_pos.ne').mpr
  rw [h.src,h.tgt,g.total]; ring

lemma nowe (A B : X.Flag) (t) : (u.map A).nowe (u.map B) t ≤ A.nowe B t := by
  obtain ⟨k,g⟩ := h.scale
  rw [Flag.nowe_eq,Flag.nowe_eq,Flag.owe_eq_val,Flag.owe_eq_val,← u.map_shift]
  apply (div_le_div_iff₀ Y.volumeUnit_pos X.volumeUnit_pos).mpr
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (g.over _ _) X.volumeUnit_pos.le
    _ = _ := by rw [h.src,h.tgt,g.total]; ring

lemma ntail (A B : X.Flag) (t) : (u.map A).ntail (u.map B) t ≤ A.ntail B t :=
  Pt.tail_le_of_owe_le _ _ _ _ _ fun _ _ => h.nowe ..

lemma nd (A B : X.Flag) : (u.map A).nd (u.map B) ≤ A.nd B :=
  Pt.d_le_of_owe_le _ _ _ _ (fun _ _ => h.nowe ..) (fun _ _ => h.nowe ..)

lemma gentle : Gentle u := fun A B t => by trop [h.ntail A B t]

lemma tail_gap (A B : X.Flag) (t) :
    A.ntail B t ^ 2 - (u.map A).ntail (u.map B) t ^ 2 ≤
      A.nd B ^ 2 - (u.map A).nd (u.map B) ^ 2 := by
  have mx : X.unitView.mass = 1 := by
    rw [X.mass_unitView,← h.src,div_self X.volumeUnit_pos.ne']
  have my : Y.unitView.mass = 1 := by
    rw [Y.mass_unitView,← h.tgt,div_self Y.volumeUnit_pos.ne']
  have r := A.unitPt.tail_sum B.unitPt t
  have s := (u.map A).unitPt.tail_sum (u.map B).unitPt t
  rw [Pt.d_shift_sq,mx] at r
  rw [Pt.d_shift_sq,my,← Flag.ntr_def,← Flag.ntr_def,h.ntr,h.ntr] at s
  cash [h.ntail B A (-t)]

variable {c : Car X} {d : Car Y}
variable {A B : X.Flag} {f g : Label}

/-- Equality in second moment forces the same marginal law. -/
lemma marginal (zc : c.Seen 0 B) (zd : d.Seen 0 (u.map B))
    (pc : c.Seen f A) (pd : d.Seen g (u.map A))
    (e : ∫ x, f x ^ 2 ∂c.law = ∫ y, g y ^ 2 ∂d.law) :
    c.law.map f = d.law.map g := by
  have : IsProbabilityMeasure (d.law.map g) :=
    (Measure.isProbabilityMeasure_map_iff pd.pl.cont.measurable.aemeasurable).2 inferInstance
  refine c.plane.marginal pc.pl ?_
  suffices tailCurve (c.plane.render f) 0 = tailCurve (d.plane.render g) 0 by
    rw [this]
    exact d.plane.tail_label pd.pl

  have j := (pc.nd_sq zc).sub (pd.nd_sq zd)
  simp only [Pi.zero_apply,sub_zero,e,sub_self] at j
  funext t
  have r := pc.seen.tail ((c.seen_zero _).mp zc) t
  have s := pd.seen.tail ((d.seen_zero _).mp zd) t
  apply le_antisymm
  · apply sub_nonpos.mp
    apply ((r.sub s).le j).mpr
    trop only [h.tail_gap A B (G.ofReal t)]
  · apply (s.le r).mpr
    trop only [pow_le_pow_left₀ (Pt.tail_nonneg ..) (h.ntail A B (G.ofReal t)) 2]

end Proportional

lemma pl_comp {φ : Phase → Phase}
    (a : PL (fun x => (φ x).1)) (b : PL (fun x => (φ x).2))
    {f} (p : PL f) : PL (f ∘ φ) := by
  induction p with
  | aff => exact ((a.scale _).add (b.scale _)).add (PL.const _)
  | sup _ _ i j => exact i.sup j
  | inf _ _ i j => exact i.inf j

lemma compose_chart (d : Car Y) {φ : Phase → Phase}
    (p : ∀ {f}, PL f → PL (f ∘ φ)) :
    Chart (fun f => d.plane.render (f ∘ φ)) where
  zero := d.plane.render_zero
  shifted h := d.plane.render_shift (p h)
  sup h k := d.plane.render_sup (p h) (p k)
  inf h k := d.plane.render_inf (p h) (p k)

lemma Carries.trace {u : CutMap X Y} {S : Focus X.unitView} {T : Focus Y.unitView}
    {F : S.Tang → T.Tang} (k : Carries u F) (h : Proportional u) (x) :
    tr (F x) = tr x := by
  obtain ⟨A,a⟩ := Car.flag_of_tang x
  obtain ⟨B,b⟩ := Car.flag_of_tang (0:S.Tang)
  have r := a.tr.sub b.tr
  have s := (k.seen a).tr.sub (k.seen b).tr
  rw [k.zero,tr_zero,sub_zero,sub_sub_sub_cancel_right,
    ← Flag.ntr_def,← Flag.ntr_def,h.ntr,h.ntr] at s
  rw [tr_zero,sub_zero,sub_sub_sub_cancel_right] at r
  exact s.unique r

lemma Proportional.relabel {u : CutMap X Y} (h : Proportional u)
    (c : Car X) (d : Car Y) {φ : Phase → Phase}
    (p : ∀ {f}, PL f → PL (f ∘ φ))
    (law : MeasurePreserving φ d.law c.law)
    (linear : ∀ v : Phase, ∃ A, c.Seen (lin v) A ∧ d.Seen (lin v ∘ φ) (u.map A))
    {f A} (a : c.Seen f A) : d.Seen (f ∘ φ) (u.map A) := by
  have lin0 : lin 0 = 0 := by funext x; simp [lin]
  obtain ⟨B,b,b'⟩ := linear 0
  rw [lin0] at b b'
  obtain ⟨F,k⟩ := h.gentle.carry ((c.seen_zero _).mp b) ((d.seen_zero _).mp b')
  suffices F (c.plane.render f) = d.plane.render (f ∘ φ) from
    ⟨p a.pl,this ▸ k.seen a.seen⟩
  refine (compose_chart d p).same (S := fun l => F (c.plane.render l))
    (fun q r s => k.mono (c.plane.mono q r s)) ?_ ?_ a.pl
  · intro g q
    rw [k.trace h, ← (c.plane.mean q).val, ← (d.plane.mean (p q)).val]
    change ∫ x, g x ∂c.law = _
    rw [← law.map_eq]
    exact integral_map law.measurable.aemeasurable q.cont.aestronglyMeasurable
  · intro x y z
    obtain ⟨C,l,l'⟩ := linear (x,y)
    have r := k.seen (l.shift z).seen
    rw [u.map_shift] at r
    exact r.unique (l'.shift z).seen
