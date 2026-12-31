module

public import OAI.NumberTheory.Langlands.DG.DMap.DMapDiag
public import OAI.NumberTheory.Langlands.DG.DMap.DMap
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
public import OAI.NumberTheory.Langlands.Probe.ForecastAPI
public import OAI.NumberTheory.Langlands.Probe.Stack
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Stacking forecasts
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG Euler Filter Topology

section
variable {ι : Type} [Fintype ι] {d : ι → ℕ} {r : TollRate}
variable [Price.RelationAPI]
  {C : DGCat.{0}} [Stable C] {A : TriCat.{0}}
  {Γ : (ι → ℤ) → C.triCat ⥤ A}

lemma Survey.disp {P V Q W z a}
    (v : Survey d Γ P V 0) (m : Forecast d Γ Q W r)
    (h : P.Close Q a) (hz : z ∈ upper) :
    (V z).Disp (W z) a := by
  have t : Thread Γ Γ P Q C.eta.h a a := by
    rw [C.eta_h]
    exact .of_square (𝟭 _) (fun _ _ => ⟨Iso.refl _⟩)
      (fun _ _ => h.disp.ge) h.disp.low ⟨_,h.mass⟩
  have g := t.reached v m hz
  rw [C.eta_h] at g
  exact g.strict.disp

variable {ι' : Type*} {l : Filter ι'}

/-- Joint continuity for probe pricing. -/
lemma Survey.tendsto {P V} (s : Survey d Γ P V 0)
    {p : ι' → Price A} {W : ι' → (ι → ℂ) → Price C.triCat}
    (m : ∀ᶠ i in l, Forecast d Γ (p i) (W i) r)
    (coeff : Tendsto p l (𝓝 P))
    {u : ι' → ι → ℂ} {z : ι → ℂ}
    (hz : z ∈ upper) (mem : ∀ᶠ i in l, u i ∈ upper)
    (param : Tendsto u l (𝓝 z)) :
    Tendsto (fun i => W i (u i)) l (𝓝 (V z)) := by
  classical
  refine tendsto_mixture (fun j : BoxPt d => (Γ (fun i => (j i : ℕ))).obj)
    (w := tint d z) (v := fun i => tint d (u i)) ?_ ?_
    (fun _ => s.eval_mass hz _) coeff ?_
    (by norm_num : (1:ℝ)/3 + 1/3 < 1) ?_
  · intro X
    rw [s.palette hz, palette_sum]
  · filter_upwards [m, mem] with i t hi
    intro X
    rw [t.palette hi, palette_sum]
  · exact tendsto_pi_nhds.mpr fun j => (continuous_tint j).continuousAt.tendsto.comp param
  · have a : Tendsto (fun i => V (u i)) l (𝓝 (V z)) :=
      (s.continuousOn z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨param,mem⟩)
    have pos : 0 < (1:ℝ)/3 := by norm_num
    filter_upwards [Price.tendsto_iff.mp a _ pos, m, mem, Price.tendsto_iff.mp coeff _ pos]
      with i close t hi cp
    exact close.disp.trans (s.disp t cp hi)

namespace Forecasted

variable (h : Forecasted d Γ r)

lemma continuousOn_price :
    ContinuousOn (fun x => h.price x.1 x.2) (Prod.snd ⁻¹' upper) := by
  rintro ⟨P,z⟩ hz
  exact (h.forecast P).survey.tendsto (l := 𝓝[Prod.snd ⁻¹' upper] (P,z)) (u := Prod.snd)
    (Eventually.of_forall fun x => h.forecast x.1)
    (continuous_subtype_val.comp continuous_fst).continuousWithinAt.tendsto
    hz self_mem_nhdsWithin continuous_snd.continuousWithinAt.tendsto

lemma continuousOn_run :
    ContinuousOn (fun x => h.run x.1 x.2) (Prod.snd ⁻¹' upper) :=
  IsInducing.subtypeVal.continuousOn_iff.mpr h.continuousOn_price

end Forecasted

end

instance : Mul TollRate := ⟨fun r s => ⟨fun x => r.cost x * s.cost x, fun x =>
  mul_pos (r.pos x) (s.pos x)⟩⟩

lemma TollRate.mul_cost (r s : TollRate) (x) : (r * s).cost x = r.cost x * s.cost x := rfl

instance : One TollRate := ⟨⟨fun _ => 1, fun _ => one_pos⟩⟩

lemma TollRate.one_cost (x) : (1 : TollRate).cost x = 1 := rfl

variable {ι κ : Type} {d : ι → ℕ} {e : κ → ℕ}

lemma box_sum {x y} :
    y ∈ box (Sum.elim d e) x ↔
    y ∘ Sum.inl ∈ box d (x ∘ Sum.inl) ∧ y ∘ Sum.inr ∈ box e (x ∘ Sum.inr) := by
  refine ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, ?_⟩
  rintro ⟨a,b⟩ (i|j)
  · exact a i
  · exact b j

lemma Temperate.sum {z : ι ⊕ κ → ℂ} {x R} (h : Temperate z x R) :
    Temperate (z ∘ Sum.inl) (x ∘ Sum.inl) R ∧ Temperate (z ∘ Sum.inr) (x ∘ Sum.inr) R :=
  ⟨⟨fun _ => h.1 _, fun _ => h.2 _⟩, ⟨fun _ => h.1 _, fun _ => h.2 _⟩⟩

variable [Fintype ι] [Fintype κ]

lemma toll_sum (x : ι ⊕ κ → ℤ) :
    toll x = toll (x ∘ Sum.inl) + toll (x ∘ Sum.inr) := Fintype.sum_sum_type _


variable {r s : TollRate} {A B : TriCat.{0}}
  {Δ : (κ → ℤ) → B ⥤ A} {P : Price A}

section
variable {C : TriCat.{0}} {Γ : (ι → ℤ) → C ⥤ B}
    {z : ι ⊕ κ → ℂ} {V : Price C} {Q : Price B}

omit [Fintype ι] [Fintype κ] in
lemma Meter.stack (b : Meter e Δ P Q (z ∘ Sum.inr) s)
    (a : Meter d Γ Q V (z ∘ Sum.inl) r) :
    Meter (Sum.elim d e) (Probe.stack Γ Δ) P V z (r*s) where
  eval h X := by
    rw [TollRate.mul_cost, mul_comm (r.cost _), mul_assoc]
    exact (b.eval h.sum.2 _).trans
      (mul_le_mul_of_nonneg_left (a.eval h.sum.1 X) (s.pos _).le)
  recover h X _ he f := by
    rw [TollRate.mul_cost, mul_assoc]
    exact a.recover h.sum.1 X (mul_nonneg (s.pos _).le he) fun x hx =>
      b.recover h.sum.2 _ he fun y hy => f (Sum.elim x y) (box_sum.mpr ⟨hx,hy⟩)

private lemma readd (p a b c d : ℝ) :
    p + (a+b) + (c+d) = p+a+c+b+d := by ring

private lemma resub (p a b c d : ℝ) :
    p - (a+b) - (c+d) = p-a-c-b-d := by ring

lemma Issue.stack {w : ι ⊕ κ → ℂ} (b : Issue e Δ P Q (z ∘ Sum.inr) (w ∘ Sum.inr))
    (a : Issue d Γ Q V (z ∘ Sum.inl) (w ∘ Sum.inl)) :
    Issue (Sum.elim d e) (Probe.stack Γ Δ) P V z w where

  ge x _ hj h := by
    rw [right_sum, toll_sum, resub]
    exact b.ge (x ∘ Sum.inr) (box_sum.mp hj).2 (a.ge (x ∘ Sum.inl) (box_sum.mp hj).1 h)
  low x _ hj h := by
    rw [left_sum, toll_sum, readd]
    exact b.low (x ∘ Sum.inr) (box_sum.mp hj).2 (a.low (x ∘ Sum.inl) (box_sum.mp hj).1 h)

lemma Redeem.stack (b : Redeem e Δ P Q (z ∘ Sum.inr))
    (a : Redeem d Γ Q V (z ∘ Sum.inl)) :
    Redeem (Sum.elim d e) (Probe.stack Γ Δ) P V z where
  ge x h := by
    rw [left_sum, add_comm, ← sub_sub]
    refine a.ge (x ∘ Sum.inl) (fun i hi => ?_)
    rw [sub_right_comm]
    refine b.ge (x ∘ Sum.inr) (fun j hj => ?_)
    have t := h (Sum.elim i j) (box_sum.mpr ⟨hi,hj⟩)
    rw [toll_sum, ← sub_sub] at t
    exact t
  low x h := by
    rw [right_sum, add_comm (right ..), ← add_assoc]
    refine a.low (x ∘ Sum.inl) (fun i hi => ?_)
    rw [add_right_comm]
    refine b.low (x ∘ Sum.inr) (fun j hj => ?_)
    have t := h (Sum.elim i j) (box_sum.mpr ⟨hi,hj⟩)
    rw [toll_sum, ← add_assoc] at t
    exact t

end


variable [Price.RelationAPI] {C : DGCat.{0}} [Stable C]
  {Γ : (ι → ℤ) → C.triCat ⥤ B} {Q : (κ → ℂ) → Price B}
  {V : (κ → ℂ) → (ι → ℂ) → Price C.triCat}

lemma Banner.stack (inner : Banner e Δ P Q)
    (outer : ∀ w, Forecast d Γ (Q w) (V w) r) :
    Banner (Sum.elim d e) (Probe.stack Γ Δ) P (fun z => V (z ∘ Sum.inr) (z ∘ Sum.inl)) where
  exact _ := TriCat.Exact.comp ((outer 0).exact _) (inner.exact _)
  complete _ := (outer _).complete _
  charge X := by
    obtain ⟨y,hy,mem⟩ := grid_room (S := upper) e 0 (fun _ h => h)
    refine Stamp.glue (fun _ hz => upper_sum hz)
      (fun x w => (Q w).Z ((Γ x).obj X))
      (fun x => inner.charge ((Γ x).obj X)) (fun w _ => (outer w).charge X)
      (fun _ j => (j : ℕ)) ?_ y hy mem
    intro i j k h
    simpa [Function.comp_def, Fin.ext_iff] using h
  continuousOn := by
    intro z hz
    let l := 𝓝[upper] z
    have c : Continuous (fun x : ι ⊕ κ → ℂ => x ∘ Sum.inl) :=
      continuous_pi (fun _ => continuous_apply _)
    have b : Continuous (fun x : ι ⊕ κ → ℂ => x ∘ Sum.inr) :=
      continuous_pi (fun _ => continuous_apply _)
    have a : ContinuousOn (fun z => Q (z ∘ Sum.inr)) (upper (ι := ι ⊕ κ)) :=
      inner.continuousOn.comp b.continuousOn (fun _ h => (upper_sum h).2)
    exact (outer _).survey.tendsto (l := l)
      (Eventually.of_forall fun x => outer (x ∘ Sum.inr)) (a z hz)
      (upper_sum hz).1 ((eventually_mem_nhdsWithin).mono fun _ h => (upper_sum h).1)
      c.continuousWithinAt

lemma Forecast.stack (inner : Forecast e Δ P Q s)
    (outer : ∀ w, Forecast d Γ (Q w) (V w) r) :
    Forecast (Sum.elim d e) (Probe.stack Γ Δ) P
      (fun z => V (z ∘ Sum.inr) (z ∘ Sum.inl)) (r*s) where
  toBanner := inner.toBanner.stack outer
  issue hz := (inner.issue (upper_sum hz).2).stack ((outer _).issue (upper_sum hz).1)
  redeem hz := (inner.redeem (upper_sum hz).2).stack ((outer _).redeem (upper_sum hz).1)
  meter hz := (inner.meter (upper_sum hz).2).stack ((outer _).meter (upper_sum hz).1)

lemma Forecasted.stack_forecast (inner : Forecasted e Δ s) (outer : Forecasted d Γ r)
    (P : {p : Price A // p.Complete}) :
    Forecast (Sum.elim d e) (Probe.stack Γ Δ) P.val
      (fun z => outer.price (inner.run P (z ∘ Sum.inr)) (z ∘ Sum.inl)) (r*s) :=
  (inner.forecast P).stack (V := fun w => outer.price (inner.run P w)) fun w =>
    outer.forecast (inner.run P w)

lemma Forecasted.stack (inner : Forecasted e Δ s) (outer : Forecasted d Γ r) :
    Forecasted (Sum.elim d e) (Probe.stack Γ Δ) (r*s) :=
  fun P => ⟨_, inner.stack_forecast outer P⟩

end OAI.NumberTheory.Langlands.Probe


/-! ### Mesh price transport -/

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG

variable [Price.RelationAPI] {ι : Type} [Fintype ι] {d : ι → ℕ}
  {A B : DGCat.{0}} [Stable A] [Stable B] {z : ι → ℂ} {r s : TollRate} {c : ℝ}

section
variable {C D : DGCat.{0}} [Stable C] [Stable D]
    {Γ : (ι → ℤ) → C.triCat ⥤ A.triCat} {Δ : (ι → ℤ) → D.triCat ⥤ B.triCat}
    {P : Price A.triCat} {Q : Price B.triCat}
    {V : (ι → ℂ) → Price C.triCat} {W : (ι → ℂ) → Price D.triCat}

lemma Survey.shows (h : Survey d Γ P V 0) (k : Forecast d Δ Q W r)
    {F : C ⟶ D} {G : A ⟶ B} (t : G.Shows P Q c)
    (sq : ∀ x X, Nonempty ((Δ x).obj (F.obj X) ≅ G.obj ((Γ x).obj X)))
    (hz : z ∈ upper) :
    F.Shows (V z) (W z) c := by
  have r : Thread Γ Δ P Q F.rep.h 0 0 :=
    .of_square G.h sq t.sends.ge t.sends.low ⟨_, fun X => (t.mass X).le⟩
  have a := r.reached h k hz
  refine ⟨t.pos, fun X => h.scaled k.toBanner hz (fun x => ?_), ?_, ?_⟩

  · rw [Q.Z_iso (sq x X).some, t.charge]
  · intro p X e
    simpa using! a.high e
  · intro p X e
    simpa using! a.low e
end

lemma Forecast.shows_diag {P : Price A.triCat} {Q : Price B.triCat} {V W}
    (h : Forecast d (tests ℤ d A) P V r)
    (k : Forecast d (tests ℤ d B) Q W s)
    {G : A ⟶ B} (t : G.Shows P Q c) (hz : z ∈ upper) :
    (G.diag (shape ℤ d)).Shows (V z) (W z) c :=
  h.survey.shows k t (fun x X => ⟨(tests ℤ d B x).mapIso (G.objDiag X)⟩) hz

variable [ForecastAPI] {P : {p : Price A.triCat // p.Complete}} {Q : {p : Price B.triCat // p.Complete}}

lemma shows_mesh (d : ι → ℕ) {G : A ⟶ B} (t : G.Shows P.val Q.val c) (hz : z ∈ upper) :
    (G.diag (shape ℤ d)).Shows (meshPrice d P z) (meshPrice d Q z) c :=
  (meshForecast d P).shows_diag (meshForecast d Q) t hz

lemma shows_mesh_id (d : ι → ℕ) {Q : {p : Price A.triCat // p.Complete}}
    (t : DMap.Shows (𝟙 A) P.val Q.val c) (hz : z ∈ upper) :
    DMap.Shows (𝟙 _) (meshPrice d P z) (meshPrice d Q z) c := by
  rw [← DMap.diag_id]
  exact shows_mesh d t hz

end OAI.NumberTheory.Langlands.Probe
