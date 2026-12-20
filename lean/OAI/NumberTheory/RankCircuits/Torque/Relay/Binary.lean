/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.Hose

public import OAI.NumberTheory.RankCircuits.Torque.Relay.Hook
public import OAI.NumberTheory.RankCircuits.Torque.Prism.ParcelStripe

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

def HX.Obj.Flag.signal (X : V.Flag) := (X.scale 2).shift (-1)

namespace Pas

variable {S : NSA.Obj.{0}} [HIdx S] [Testable S]

omit [Testable S] in
lemma Board.Striped.shift {b : Board S V} {f : Paint S} {X}
    (x : b.Striped f X) (r m) :
    b.Striped (f + iconst S r) (X.shift r m) := by
  intro t
  rw [Flag.cut_shift,x]
  congr 2
  standardize
  funext s
  simp

variable [Nonempty S]

private lemma d_const_sq_res (v : V.unitView.mass = 1)
    (x y : ℝˢ) (u : G.Mod x) (w : G.Mod y) :
    ((V.unitView.const (G.res x)).d (V.unitView.const (G.res y)))^2 =
      G.res ((x-y)^2) := by
  rw [Scale.res_pow (u.sub w),Scale.res_sub u w]
  conv_rhs => rw [← mul_one (_^2),← v]
  flat (0 : V.unitView.Pt)
  cash

lemma Stacks.faint {b : Board S V} {z : G.R} (st : Stacks z b)
    (v : V.unitView.mass = 1)
    {f g : Paint S} {X Y} (x : b.Striped f X) (y : b.Striped g Y)
    (pf : Printable G f) (pg : Printable G g)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (l : hexpect (HDist.unif S) (fun i => (f i - g i)^2) ≺ 1) :
    Ink.Blur X Y := by
  rw [x.eq (st.covers.stripe pf), y.eq (st.covers.stripe pg)]
  have h := (st.parcel_stripe pf hf G.mod_one (by rw [Scale.res_one]; trop)).d_sq
    (st.parcel_stripe pg hg G.mod_one (by rw [Scale.res_one]; trop))
  have e i := d_const_sq_res v (f i) (g i) (by trop [hf i]) (by trop [hg i])
  simp only [e] at h
  rw [rexpect, reval_res (G := G) (HDist.measure (HDist.unif S)) (g := fun i => (f i - g i)^2)
    (by legal) (by intro i; trop [hf i,hg i])] at h
  rw [← hexpect] at h
  rtrop

end Pas

namespace Prism

@[internal] def first (S : NSA.Obj.{0}) (i : Bool) : Orders S :=
  ★(fun _ => ⟨i, fun _ => false⟩)

lemma first_false (S) : first S false = natural S := by standardize; rfl

namespace Rotor

variable {S : NSA.Obj.{0}} {m : ℕˢ} (D : Rotor S m)

lemma first_free (i) : hpFree D.strip (first _ i) := by standardize; intros s j; rfl

lemma sign_first (i) :
    icomp (halfBit m) (D.pos (first _ i)) =
      (2:ℝˢ) • D.plug.wink i 1 + iconst _ (-1) := by
  apply arr_ext; intro s
  rw [icomp_apply,D.half_pos]
  standardize
  simp
  split <;> norm_num

lemma half_abs (m) (i) : |halfBit m i| ≤ 1 := by
  standardize; dsimp; split <;> simp

lemma half_print (m) : Printable G (halfBit m) := by
  refine ⟨le_trans (b:=2) ?_ (by trop), fun i => by trop [half_abs m i]⟩
  standardize
  norm_cast
  apply le_trans _ ((Finset.card_insert_le (1:ℝ) {-1}).trans (by simp))
  apply Finset.card_le_card
  intro x hx
  obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
  split <;> simp

variable [HIdx S] [Testable S] [Nonempty S] {D}

lemma Valid.faint {t} (h : D.Valid t) {b : Board S V} {z : G.R} (st : Stacks z b)
    (v : V.unitView.mass = 1)
    (large : QS 400000 < G) (thin : D.θ ≺ 1) (i) :
    Ink.Blur (b.stripe (D.paint (first _ i))) (b.band D.plug i).flag.signal := by
  obtain ⟨p,hp⟩ := D.seated _ (D.first_free i)
  have := hp_nonempty p
  have := hose p
  have c := h.paint_printable large (first _ i)
  apply (st.focus p).faint v (f:=D.brush) (g:=halfBit m)
  · apply (Board.striped_focus ..).mpr
    rw [hp]
    exact st.covers.stripe c
  · apply (Board.striped_focus ..).mpr
    rw [hp,D.sign_first]
    exact ((st.covers.band_striped D.plug i).shrink (by norm_num) _).shift _ _
  · apply c.mono
    unfold paint
    rw [← hp]
    obtain ⟨s⟩ := ‹Nonempty S›
    revert s; standardize; intro s
    exact fun j => ⟨p.put s j,by simp⟩
  · exact half_print _
  · exact D.brush_abs
  · exact half_abs _
  · have l : 0 ≤ hexpect (HDist.unif (Rows m)) (fun i => (D.brush i - halfBit m i)^2) := by
      standardize
      apply FMeasure.nonneg
      intro i; exact sq_nonneg _
    trop [h.brush_gap]

omit [HIdx S] [Testable S] [Nonempty S] in
lemma wink_order (i) {r} (hr : 0 ≤ r) :
    D.ordered (first _ (!i)) (D.plug.wink i r) := by
  standardize with hr
  intro s t _ h
  unfold Rail.pos at h
  rw [Rail.get_eq _ s,Rail.get_eq _ t, Fin.le_def] at h
  dsimp at h ⊢
  split
  · split
    · exact le_rfl
    rename_i g k
    simp [Route.pos_apply,g,Bool.eq_not_of_ne k] at h
    omega
  · split <;> simp [hr]
