module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Basic

/-! Degree and pole inequalities. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)

theorem good_prod {X Y} :
    (A.prod B).Good (X.prod Y) ↔ A.Good X ∧ B.Good Y := by
  simp [Good,deg_prod]

variable {A B} {C : W.Bundle}
variable {f g : A.obj ⟶ₒ B.obj} {f' : B.obj ⟶ₒ C.obj} {k t : ℝ} {X : A.obj.Cut} {Y : B.obj.Cut}

omit [W.Sound] in
theorem Fee.mono (h : A.Fee B f k) (hle : k ≤ t) : A.Fee B f t :=
  le_trans h (by gcongr; exact WithBot.coe_le_coe.mpr hle)

omit [W.Sound] in
theorem Fee.rational (h : A.Fee B f k) : A.Rational B f := ⟨_,h⟩

theorem Fee.grade (h : A.Fee B f k) (X Y) :
    A.deg X + B.deg Y ≤ A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) + ↑k := by
  simpa using h.rebate X Y ∅ 0 (by simp)

theorem Integral.grade (h : A.Integral B f) (X Y) :
    A.deg X + B.deg Y ≤ A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) := by
  simpa using Fee.grade h X Y

theorem Fee.nonneg (h : A.Fee B f k) : 0 ≤ k := by
  simpa using h.grade ⊥ ⊥


theorem Fee.map (h : A.Fee B f k) (X) :
    A.deg X ≤ A.deg (X ⊓ f.ker) + B.deg (f.map X) + ↑k := by
  simpa using h.grade X ⊥

theorem Integral.map (h : A.Integral B f) (X) :
    A.deg X ≤ A.deg (X ⊓ f.ker) + B.deg (f.map X) := by
  simpa using h.grade X ⊥

theorem Integral.map_inj (h : A.Integral B f) (hf : Function.Injective f) (X) :
    A.deg X ≤ B.deg (f.map X) := by
  simpa [Obj.Hom.ker_eq_bot.mpr hf] using h.map X

theorem supermod (A : W.Bundle) (X Y) :
    A.deg X + A.deg Y ≤ A.deg (X ⊓ Y) + A.deg (X ⊔ Y) := by
  simpa using A.integral_id.grade X Y

theorem Rational.grade (h : A.Rational B f) (hx : A.Good X) (hy : B.Good Y) :
    A.Good (X ⊓ f.comap Y) ∧ B.Good (f.map X ⊔ Y) := by
  obtain ⟨k,h⟩ := h
  have t := h.grade X Y
  rw [hx.price,hy.price,← WithBot.coe_add] at t
  simpa [Good] using ((WithBot.bot_lt_coe _).trans_le t).ne'

theorem Rational.map (h : A.Rational B f) (hx : A.Good X) : B.Good (f.map X) := by
  simpa using (h.grade hx B.good_bot).2

theorem Rational.comap (h : A.Rational B f) (hy : B.Good Y) : A.Good (f.comap Y) := by
  simpa using (h.grade A.good_top hy).1


theorem Rational.ker (h : A.Rational B f) : A.Good f.ker := h.comap B.good_bot
theorem Rational.range (h : A.Rational B f) : B.Good f.range := h.map A.good_top

theorem Good.inf {X' : A.obj.Cut} (hx : A.Good X) (hy : A.Good X') : A.Good (X ⊓ X') := by
  simpa using (A.integral_id.rational.grade hx hy).1

theorem Good.sup {X' : A.obj.Cut} (hx : A.Good X) (hy : A.Good X') : A.Good (X ⊔ X') := by
  simpa using (A.integral_id.rational.grade hx hy).2

theorem Good.prod (hx : A.Good X) (hy : B.Good Y) : (A.prod B).Good (X.prod Y) :=
  (A.good_prod B).mpr ⟨hx,hy⟩

theorem Rational.graph (h : A.Rational B f) : (A.prod B).Good f.graph := by
  obtain ⟨k,h⟩ := h
  simpa [Good] using ((bot_lt_iff_ne_bot.mpr A.good_top).trans_le h).ne'

theorem rational_iff : A.Rational B f ↔ (A.prod B).Good f.graph := by
  refine ⟨Rational.graph, fun h => ⟨A.mass - (A.prod B).price f.graph, ?_⟩⟩
  rw [Fee,h.price,deg_top,← WithBot.coe_add,add_sub_cancel]


theorem Fee.comp_integral (h : B.Fee C f' k) (hf : A.Integral B f) :
    A.Fee C (f'.comp f) k := by simpa using Fee.comp h hf

theorem Integral.comp_fee (h : B.Integral C f') (hf : A.Fee B f k) :
    A.Fee C (f'.comp f) k := by simpa using Fee.comp h hf

theorem Integral.comp (h : B.Integral C f') (hf : A.Integral B f) :
    A.Integral C (f'.comp f) := h.comp_fee hf

theorem Integral.add (h : A.Integral B f) (hg : A.Integral B g) : A.Integral B (f+g) := by
  simpa using Fee.add h hg

theorem Integral.neg (h : A.Integral B f) : A.Integral B (-f) := Fee.neg h

theorem Fee.sub (h : A.Fee B f k) (hg : A.Fee B g t) : A.Fee B (f-g) (k+t) := by
  rw [sub_eq_add_neg]; exact h.add hg.neg

theorem Integral.sub (h : A.Integral B f) (hg : A.Integral B g) : A.Integral B (f-g) := by
  rw [sub_eq_add_neg]; exact h.add hg.neg

theorem Rational.comp (h : B.Rational C f') (hf : A.Rational B f) :
    A.Rational C (f'.comp f) := by
  obtain ⟨_,h⟩ := h; obtain ⟨_,hf⟩ := hf
  exact (h.comp hf).rational

theorem Rational.add (h : A.Rational B f) (hg : A.Rational B g) : A.Rational B (f+g) := by
  obtain ⟨_,h⟩ := h; obtain ⟨_,hg⟩ := hg
  exact (h.add hg).rational


theorem Rational.neg (h : A.Rational B f) : A.Rational B (-f) := by
  obtain ⟨_,h⟩ := h; exact h.neg.rational

theorem Fee.prod {g : A.obj ⟶ₒ C.obj} (h : A.Fee B f k) (hg : A.Fee C g t) :
    A.Fee (B.prod C) (f.prod g) (k+t) := by
  have u := ((B.integral_inl C).comp_fee h).add ((B.integral_inr C).comp_fee hg)
  convert u using 1
  ext x
  exact (Prod.ext (add_zero _) (zero_add _)).symm

theorem Integral.prod {g : A.obj ⟶ₒ C.obj} (h : A.Integral B f) (hg : A.Integral C g) :
    A.Integral (B.prod C) (f.prod g) := by simpa using Fee.prod h hg

theorem Integral.prodMap {D : W.Bundle} {g : C.obj ⟶ₒ D.obj}
    (h : A.Integral B f) (hg : C.Integral D g) :
    (A.prod C).Integral (B.prod D) (f.prodMap g) :=
  (h.comp (A.integral_fst C)).prod (hg.comp (A.integral_snd C))

theorem Integral.map_iso {g : B.obj ⟶ₒ A.obj}
    (h : A.Integral B f) (k : B.Integral A g)
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f) (X) :
    B.deg (f.map X) = A.deg X := by
  apply le_antisymm _ (h.map_inj l.injective X)
  have t := k.map_inj r.injective (f.map X)
  rwa [← Obj.Hom.comp_map, show g.comp f = A.obj.id from Obj.Hom.ext l,
    Obj.Hom.id_map] at t


theorem swap_degree (A B : W.Bundle) (Z : (A.obj ×ₒ B.obj).Cut) :
    (B.prod A).deg (((A.obj.snd B.obj).prod (A.obj.fst B.obj)).map Z) =
      (A.prod B).deg Z :=
  ((A.integral_snd B).prod (A.integral_fst B)).map_iso
    ((B.integral_snd A).prod (B.integral_fst A))
    (fun _ => rfl) (fun _ => rfl) Z

omit [W.Sound] in
theorem graph_swap {g : B.obj ⟶ₒ A.obj}
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f) :
    ((A.obj.snd B.obj).prod (A.obj.fst B.obj)).map f.graph = g.graph := by
  ext ⟨y,x⟩
  rw [Obj.Hom.mem_map]
  change _ ↔ g y = x
  refine ⟨?_,fun h => ⟨(x,y), h ▸ r y, rfl⟩⟩
  rintro ⟨⟨x,y⟩,h,e⟩
  change f x = y at h
  subst y
  cases e
  exact l x


theorem Fee.inverse (h : A.Fee B f k) {g : B.obj ⟶ₒ A.obj}
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f) :
    B.Fee A g (k + (B.mass - A.mass)) := by
  rw [Fee,deg_top,← graph_swap l r,swap_degree,WithBot.coe_add,← add_assoc]
  apply le_trans _ (add_le_add_left h _)
  rw [deg_top,← WithBot.coe_add,add_sub_cancel]

theorem Integral.inverse (h : A.Integral B f) {g : B.obj ⟶ₒ A.obj}
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f)
    (hm : B.mass ≤ A.mass) :
    B.Integral A g :=
  (Fee.inverse h l r).mono (by rw [zero_add]; exact sub_nonpos.mpr hm)

theorem Rational.inverse (h : A.Rational B f) {g : B.obj ⟶ₒ A.obj}
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f) : B.Rational A g := by
  obtain ⟨_,h⟩ := h
  exact (h.inverse l r).rational

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
