module

public import OAI.NumberTheory.ShaAV.Line.Pull
public import OAI.NumberTheory.ShaAV.Line.Reembed
public import OAI.NumberTheory.ShaAV.Line.Saturation
import OAI.NumberTheory.ShaAV.PV.Const
import OAI.NumberTheory.ShaAV.PV.ProdMap

/-!
# Symmetric projective embeddings

Reembed by the graph of negation followed by Segre. Negation now permutes
the coordinate functions. Repeat the same construction: each step now squares the
positive line, so eventually we reach saturation.

This procedure commutes with coordinate conjugation, and in particular can
be applied without a field extension. It works after a simplicity reduction
(or independently). The downstream argument works with the resulting
polarization; we do not need it to be principal.
-/

public section
set_option autoImplicit false

noncomputable section

namespace SAV.AV

open PV Filter OAI.NumberTheory.ShaFiniteness

variable (X : AV)

private def pair (x : X) : X × X := (x, -x)

private theorem closed_graph : (X.prod X).IsClosed {w | w.2 = -w.1} :=
  (X.reg_snd X).isClosed_eq (X.reg_neg.comp (X.reg_fst X))

/-- Reembedded PV; keep original point type. -/
private abbrev nextPV : PV where
  pts := X
  ι := (X.prod X).ι
  coord x := (X.prod X).coord (pair X x)
  coord_injective := fun _ _ h ↦ congrArg Prod.fst ((X.prod X).coord_injective h)
  normalized x := (X.prod X).normalized _
  cut := by
    intro u hn khu
    obtain ⟨w, rfl⟩ := (X.prod X).cut hn fun d P hP h ↦
      khu d P hP (fun _ ↦ h _)
    have he : w.2 = -w.1 := by
      by_contra h
      letI := (X.prod X).top
      obtain ⟨d, f, hf, hfw, hsub⟩ := (X.prod X).mem_nhds.mp
        ((closed_graph X).isOpen_compl.mem_nhds h)
      obtain ⟨P, hP, rfl⟩ := (X.prod X).mem_forms.mp hf
      apply hfw
      rw [ev_apply]
      apply khu d P hP
      intro x
      rw [← ev_apply]
      by_contra hne
      exact hsub hne rfl
    exact ⟨w.1, congrArg _ (Prod.ext rfl he.symm)⟩

private theorem go : X.Reg (nextPV X) id :=
  show X.Reg (X.prod X) (pair X) from (Reg.id X).pair X.reg_neg

private theorem back : (nextPV X).Reg X id := by
  have h : (nextPV X).Reg (X.prod X) (pair X) :=
    show (nextPV X).Reg (nextPV X) id from Reg.id _
  exact (X.reg_fst X).comp h

private abbrev nextAV : AV where
  toPV := nextPV X
  add := X.add
  irred := @Function.Surjective.irreducibleSpace
    _ _ X.top (nextPV X).top _ (go X).continuous Function.surjective_id X.irred
  reg_add :=
    go X |>.comp <| X.reg_add.comp <|
      ((back X).comp ((nextPV X).reg_fst _)).pair
        ((back X).comp ((nextPV X).reg_snd _))
  reg_neg := (go X).comp <| X.reg_neg.comp (back X)

/-- Negation maps the set of coordinate functions into itself (and so,
as an involution, permutes that set). -/
@[expose] def NegPerm : Prop :=
  ∀ i, ∃ j, ∀ x, X.coord (-x) i = X.coord x j

private theorem nextAV_negPerm : NegPerm (nextAV X) := by
  intro i
  let a := (ofLex i).1
  let b := (ofLex i).2
  refine ⟨toLex (b, a), ?_⟩
  intro x
  change X.coord (-x) a * X.coord (- -x) b = X.coord x b * X.coord (-x) a
  rw [neg_neg, mul_comm]

open scoped Pointwise in
private theorem nextAV_forms (hs : NegPerm X) (d : ℕ) :
    (nextAV X).forms d = X.forms (d + d) := by
  have h1 : (nextAV X).forms 1 = X.forms (1 + 1) := by
    rw [← forms_mul, forms_one, forms_one, Submodule.span_mul_span]
    congr 1
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      let a := (ofLex i).1
      let b := (ofLex i).2
      obtain ⟨c, hc⟩ := hs b
      refine Set.mem_mul.mpr ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, ?_⟩
      funext x
      change X.coord x a * X.coord x c = X.coord x a * X.coord (-x) b
      rw [hc]
    · rintro _ h
      obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Set.mem_mul.mp h
      obtain ⟨c, hc⟩ := hs b
      refine ⟨toLex (a, c), ?_⟩
      funext x
      change X.coord x a * X.coord (-x) c = X.coord x a * X.coord x b
      rw [← hc, neg_neg]
  induction d with
  | zero => rw [zero_add, forms_zero, forms_zero]
  | succ d ih =>
      rw [← forms_mul, h1, ih, forms_mul]
      congr 1
      omega

private theorem nextAV_saturated (hs : NegPerm X) (d : ℕ)
    (h : X.Saturated (d + d)) : (nextAV X).Saturated d := by
  intro f hf
  rw [nextAV_forms X hs]
  apply h
  intro x
  obtain ⟨n, g, hg, hgx, hfg⟩ := hf x
  rw [nextAV_forms X hs] at hg hfg
  rw [show d + n + (d + n) = d + d + (n + n) by omega] at hfg
  exact ⟨n + n, g, hg, hgx, hfg⟩

private def Isom (Y : AV) : Prop :=
  ∃ e : X ≃+ Y, X.Reg Y e ∧ Y.Reg X e.symm ∧
    ∀ g, X.Stable g → Y.Stable g ∧ ∀ x, e (X.act g x) = Y.act g (e x)

private theorem Isom.refl : Isom X X :=
  ⟨AddEquiv.refl _, Reg.id _, Reg.id _, fun _ h ↦ ⟨h, fun _ ↦ rfl⟩⟩

private theorem Isom.trans {X Y Z : AV} (hxy : Isom X Y) (hyz : Isom Y Z) :
    Isom X Z := by
  obtain ⟨e, he, he', heq⟩ := hxy
  obtain ⟨f, hf, hf', hfq⟩ := hyz
  refine ⟨e.trans f, hf.comp he, he'.comp hf', ?_⟩
  intro g hg
  obtain ⟨hy, hy'⟩ := heq g hg
  obtain ⟨hz, hz'⟩ := hfq g hy
  exact ⟨hz, fun x ↦ (congrArg f (hy' x)).trans (hz' _)⟩

private theorem isom_nextAV : Isom X (nextAV X) := by
  refine ⟨AddEquiv.refl X, go X, back X, ?_⟩
  have hcoord (g : AutC) (hg : X.Stable g) (x : X) :
      (nextAV X).coord (X.act g x) = g ∘ (nextAV X).coord x := by
    funext i
    let a := (ofLex i).1
    let b := (ofLex i).2
    change X.coord (X.act g x) a * X.coord (-X.act g x) b =
      g (X.coord x a * X.coord (-x) b)
    rw [map_mul, ← hg.act_neg, hg.coord_act, hg.coord_act]
  intro g hg
  have he (x : X) : (nextAV X).act g x = X.act g x :=
    act_eq (X := (nextAV X)) (hcoord g hg x)
  refine ⟨⟨stable_of_exists (fun x ↦ ⟨_, hcoord g hg x⟩)
    (fun x ↦ ⟨_, hcoord g⁻¹ hg.inv x⟩), ?_⟩, fun x ↦ (he x).symm⟩
  intro x y
  rw [he, he, he]
  exact hg.act_add x y

private theorem mk_of_bound (hs : NegPerm X)
    (D : ℕ) (hD : ∀ d > D, X.Saturated d) :
    ∃ Y : AV, Isom X Y ∧ NegPerm Y ∧ (∀ d, Y.Saturated d) := by
  induction D generalizing X with
  | zero =>
      refine ⟨X, Isom.refl X, hs, fun d ↦ ?_⟩
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact X.saturated_zero X.irred
      · exact hD d hd
  | succ D ih =>
      obtain ⟨Y, e, h⟩ := ih (nextAV X) (nextAV_negPerm X)
        (fun d hd ↦ nextAV_saturated X hs d (hD _ (by omega)))
      exact ⟨Y, (isom_nextAV X).trans e, h⟩

/-- There is a projective reembedding with full section ring on which
negation permutes coordinate functions. -/
theorem reembed_negPerm :
    ∃ (Y : AV) (e : X ≃+ Y), X.Reg Y e ∧ Y.Reg X e.symm ∧
    (∀ d, Y.Saturated d) ∧ NegPerm Y ∧
    ∀ g, X.Stable g → Y.Stable g ∧ ∀ x, e (X.act g x) = Y.act g (e x) := by
  obtain ⟨D, hD⟩ := eventually_atTop.mp (nextAV X).eventually_saturated
  obtain ⟨Y, h, hs, full⟩ := mk_of_bound (nextAV X) (nextAV_negPerm X) D
    (fun d hd ↦ hD d hd.le)
  obtain ⟨e, he, he', heq⟩ := (isom_nextAV X).trans h
  exact ⟨Y, e, he, he', full, hs, heq⟩

end SAV.AV

namespace SAV

theorem AV.NegPerm.pull_neg_hyper {X : AV} (h : X.NegPerm) :
    X.pull X (fun x ↦ -x) X.hyper = X.hyper := by
  apply X.eq_hyper
  intro i
  obtain ⟨j, hj⟩ := h i
  have he : X.var i = X.var j ∘ (fun x ↦ -x) :=
    funext fun x ↦ by simpa only [Function.comp_apply, PV.var, neg_neg] using hj (-x)
  rw [he]
  exact PV.Line.comp_mem (X.var_mem_Γ j) X.reg_neg

/-- Applying the standard-law construction to the reembedding. -/
theorem reembedKit
    (hstd : ∀ X : AV, X.Full →
      X.cls (X.pull X (fun x ↦ -x) X.hyper) = X.cls X.hyper → X.Standard) :
    ReembedKit where
  reembed X := by
    obtain ⟨Y, e, he, he', h, hn, heq⟩ := X.reembed_negPerm
    exact ⟨Y, e, he, he', hstd Y (PV.full_of_saturated h)
      (congrArg _ hn.pull_neg_hyper), heq⟩

end SAV
