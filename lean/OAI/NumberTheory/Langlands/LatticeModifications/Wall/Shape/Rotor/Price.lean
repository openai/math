module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Swing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ToneLine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz

/-!
# Horizontal price in a rotation

For the `Match.aspect` construction, or indeed any span of raw
special groupoids into old and new with compatible actors at level
one, the horizontal prices agree after pull to the span.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

open _root_.CategoryTheory AG

section
variable {n : ℕ} {E L : Type} [CommRing L]
  (x : Step n E) (θ : Equiv.Perm E) (F : L →+* L)

set_option backward.isDefEq.respectTransparency.types false in
private def idx (e : E) (hi) :
    x.BlockIdx e hi ≃ (x.map θ).BlockIdx (θ e) hi :=
  Equiv.subtypeEquiv (Equiv.refl _) (by
    intro i; cases hi <;> simp [Step.blockPred,Step.High])

private lemma shifted (e : E) (hi) (a : Gauge n E L) :
    ((x.map θ).block (θ e) hi (Gauge.matrix (Gauge.shiftMap θ F a))).det =
      F (x.block e hi (Gauge.matrix a)).det := by
  have eq : (((x.map θ).block (θ e) hi (Gauge.matrix (Gauge.shiftMap θ F a))).submatrix
      (idx x θ e hi) (idx x θ e hi)) = F.mapMatrix (x.block e hi (Gauge.matrix a)) := by
    ext i j
    change F (Gauge.matrix a (θ.symm (θ e)) i j) = F (Gauge.matrix a e i j)
    rw [Equiv.symm_apply_apply]
  rw [RingHom.map_det, ← eq, Matrix.det_submatrix_equiv_self]

end

variable {R : Roster} {S : Shape R} {r : S.Rotor} {L : R.Alg}

private lemma before (i) (j) (e) (hi) (u : S.Actor 1 L) :
    S.tone i j e hi u =
    R.res₁ L (((S.profile i).step j).block e hi (Gauge.matrix ((u i).1 j).1)).det := by
  rw [RingHom.map_det]; rfl

private lemma flank (x : S.atlas 1 L) (u : S.Actor 1 L) (i) (j) :
    ((r.actor x u i).1 (.inl ((r.wheel i).e j))).1 =
      Gauge.wind R.σ (R.psi 1 L) ((r.wheel i).k j) ((u i).1 (.inl j)).1 :=
  congrArg Prod.fst ((r.wheel i).flank_leg _ _ _)

lemma Mild.tone_leg (h : r.Mild) (x : S.atlas 1 L) (u : S.Actor 1 L)
    (i) (j) (e : R.E) (hi) :
    r.dst.tone i (.inl ((r.wheel i).e j)) ((R.σ ^ (r.wheel i).k j) e) hi (r.actor x u) =
      S.tone i (.inl j) e hi u ^ (r.scale ⟨i,.inl j⟩ : ℕ) := by
  have step : (r.dst.profile i).step (.inl ((r.wheel i).e j)) =
      ((S.profile i).step (.inl j)).map (R.σ ^ (r.wheel i).k j) :=
    (r.wheel i).step_eq j
  rw [before,step,flank,Gauge.wind,shifted,before]
  rcases h.scale_cases ⟨i,.inl j⟩ with ⟨l,a⟩ | ⟨l,a⟩

  · rw [lap] at l
    rw [l,a,zpow_zero,pow_one]; rfl
  · rw [lap] at l
    rw [l,a,zpow_one]
    exact RingHom.congr_fun (R.res₁_twist L) _

lemma tone_aux (r : S.Rotor) (x : S.atlas 1 L) (u : S.Actor 1 L)
    (i) (j) (e) (hi) :
    r.dst.tone i (.inr j) e hi (r.actor x u) =
      S.tone i (.inr j) e hi u := rfl

private def panelTone (S : Shape R) (i : S.Panel) (u : S.Actor 1 L) : L :=
  S.tone i.1 i.2 (((S.profile i.1).step i.2).factor) true u

set_option backward.isDefEq.respectTransparency.types false in
private lemma tone_pow (h : r.Mild) (x : S.atlas 1 L) (u : S.Actor 1 L) (i) :
    panelTone r.dst (r.panel i) (r.actor x u) =
      panelTone S i u ^ (r.scale i : ℕ) := by
  rcases i with ⟨i,j|j⟩
  · have step : ((r.dst.profile i).step (.inl ((r.wheel i).e j))).factor =
        (R.σ ^ (r.wheel i).k j) (((S.profile i).step (.inl j)).factor) :=
      congrArg Step.factor ((r.wheel i).step_eq j)
    rw [show r.panel _ = ⟨i,.inl ((r.wheel i).e j)⟩ from rfl]
    dsimp only [panelTone]
    rw [step]
    exact h.tone_leg ..
  · simp [scale,lap]
    rfl

section
variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

private def power (c : G.Char) (n : ℕ) : G.Char where
  fn a := c.fn a ^ n
  map _ _ := by rw [map_pow,c.map]
  comp _ _ _ := by rw [c.comp,mul_pow]
  unit _ := (c.unit _).pow _

private lemma cls_power (c d : G.Char) (n : ℕ)
    (h : ∀ {A} (a : G.arr A), d.fn a = c.fn a ^ n) :
    d.line.cls = n • c.line.cls := by
  induction n generalizing d with
  | zero =>
    rw [zero_smul]
    exact d.cls_zero fun a => by rw [h,pow_zero]
  | succ n ih =>
    rw [succ_nsmul, ← ih (power c n) (fun _ => rfl)]
    exact GD.Char.cls_add _ _ _ fun a => by rw [h,pow_succ]; rfl

end

variable {X : Space R.k} {G : GD X} {f : X ⟶ S.atlas 1} {g : X ⟶ r.dst.atlas 1}

/-- Every arrow in the second chart is the rotated actor of its
first-chart counterpart at some point. -/
def Tracks (F : GD.Map G (S.gd 1) f) (G' : GD.Map G (r.dst.gd 1) g) : Prop :=
  ∀ {A} (a : G.arr A), ∃ x, (G'.arr.app a).actor = r.actor x (F.arr.app a).actor

private def char (S : Shape R) (i : S.Panel) : (S.gd 1).Char :=
  S.toneChar i.1 i.2 (((S.profile i.1).step i.2).factor) true

variable {F : GD.Map G (S.gd 1) f} {D : GD.Map G (r.dst.gd 1) g}

lemma Tracks.price (e : Tracks (r := r) F D) (h : r.Mild) (i : S.Panel) :
    ((r.dst.panelLine (r.panel i)).pull D).cls =
      (r.scale i : ℕ) • ((S.panelLine i).pull F).cls := by
  apply cls_power ((char S i).pull F) ((char r.dst (r.panel i)).pull D)
  intro A a
  change panelTone r.dst (r.panel i) (D.arr.app a).actor =
    panelTone S i (F.arr.app a).actor ^ (r.scale i : ℕ)
  obtain ⟨x,hx⟩ := e a
  rw [hx,tone_pow h]

lemma Tracks.price_real (e : Tracks (r := r) F D) (h : r.Mild) (i : S.Panel) :
    EPicR.cls ((r.dst.panelLine (r.panel i)).pull D) =
      ((R.p : ℝ)^r.lap i) • EPicR.cls ((S.panelLine i).pull F) := by
  have eq : ((r.scale i : ℕ) : ℝ) = (R.p : ℝ)^r.lap i := by
    rcases h.scale_cases i with ⟨d,l⟩ | ⟨d,l⟩ <;> simp [l,d]
  rw [← eq, Nat.cast_smul_eq_nsmul]
  rw [EPicR.cls, EPicR.cls, e.price h, map_nsmul]

lemma signed_back (r : S.Rotor) (w : r.dst.Panel → ℝ) (i) :
    S.signed (r.symm.width w) i =
      r.dst.signed w (r.panel i) * (R.p:ℝ)^r.lap i := by
  rcases i with ⟨i,j|j⟩
  · rw [signed_inl,r.back_width, ← neg_mul]; rfl
  · rw [signed_inr,r.back_width]; rfl

lemma Tracks.widthPrice (e : Tracks (r := r) F D) (h : r.Mild) (w) :
    EPicR.pull D (r.dst.widthPrice w) =
      EPicR.pull F (S.widthPrice (r.symm.width w)) := by
  rw [widthPrice_signed_formula,widthPrice_signed_formula,map_sum,map_sum]
  symm
  apply Fintype.sum_equiv r.panel
  intro i
  rw [map_smul,map_smul,EPicR.pull_cls,EPicR.pull_cls,e.price_real h,r.signed_back,smul_smul]

lemma Mild.hrz (h : r.Mild)
    {O : Layer S} {O' : Layer r.dst} (Y : Special O) (Z : Special O')
    {j : X ⟶ Y.space} {k : X ⟶ Z.space}
    (u : GD.Map G Y.gd j) (v : GD.Map G Z.gd k)
    (le : (O'.level : ℕ∞) ≤ O.level)
    (pos : (1 : ℕ∞) ≤ O'.level)
    (actors : ∀ {A} (a : G.arr A), ∃ x,
      (v.arr.app a).actor = r.actor x (Actor.lower le (u.arr.app a).actor))
    (w) :
    EPicR.pull v (Z.hrz w) = EPicR.pull u (Y.hrz (r.symm.width w)) := by
  rw [Z.hrz_eq pos,Y.hrz_eq (pos.trans le), ← EPicR.pull_comp, ← EPicR.pull_comp]
  apply Tracks.widthPrice _ h
  intro A a
  obtain ⟨x,hx⟩ := actors a
  refine ⟨(S.forget pos).app x, ?_⟩
  change (Actor.lower pos (v.arr.app a).actor) =
    r.actor _ (Actor.lower (pos.trans le) (u.arr.app a).actor)
  rw [hx, ← r.actor_lower, Actor.lower_lower]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
