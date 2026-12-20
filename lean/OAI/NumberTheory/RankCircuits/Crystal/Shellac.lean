module
public import OAI.NumberTheory.RankCircuits.Grid.Adelic
public import OAI.NumberTheory.RankCircuits.Crystal.Enamel
public import OAI.NumberTheory.RankCircuits.Crystal.Thin
import OAI.NumberTheory.RankCircuits.Place.Complete

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA

open Growth ScaleSeq Square Harp
variable {E : EC.Env} {p : HPrime}
variable {I J : Obj.{0}} [HFinite I] [HFinite J]

theorem Varnish.clone {A : (field E).mat I I} (h : Varnish E A)
    {F : (field E).mat I I → (field E).mat J J} (hf : NF.Clones F) : Varnish E (F A) :=
  ⟨h.1.clone hf, hf.full h.2.1,fun _ g => hf.unitAt (h.2.2 _ g)⟩

omit [HFinite I] in
lemma lacquer_of_clear {A : (field E).mat I I} (h : NF.Clears A 1 sealCost) :
    Lacquer E A :=
  ⟨1, by rwa [show (field E).nn 1 = 1 by standardize; simp],
    fun p _ => by standardize; exact p.prop.not_dvd_one⟩

open Crystal.Recess

lemma varnish_pm (E : EC.Env) (σ : HPerm I) : Varnish E ((field E).pm σ) := by
  refine ⟨lacquer_of_clear (((field E).clears_pm σ).mono (by trop)), (field E).full_pm σ,
    fun p _ => ?_⟩
  refine NF.UnitAt.linv (B:=(field E).pm σ⁻¹) ?_ ?_ ?_
  · rw [←NF.pm_mul,inv_mul_cancel,NF.pm_one]
  all_goals standardize; intro v; exact cross_bounded v _

lemma varnish_one (E : EC.Env) : Varnish E (1 : (field E).mat I I) :=
  (field E).pm_one ▸ varnish_pm E _

lemma varnish_noteLine (a : Note E) : Varnish E (play (noteLine a)) :=
  ⟨lacquer_noteLine _, (ringing_note a).full,fun _ h => unitAt_noteLine a h.1⟩

@[internal] def Sleek (A : ActorMat E) := ★[r := Q 10000000](ThinRow r A)

lemma sleek_pm (σ : HPerm (Actor E)) : Sleek ((field E).pm σ) := by
  have h : 0 ≤ Q 10000000 := by trop
  standardize with h; exact thin_cross h σ

lemma Sleek.right_pm {A : ActorMat E} (h : Sleek A) (σ : HPerm (Actor E)) :
    Sleek (A * (field E).pm σ) := by
  have g := NF.mul_pm_apply A σ
  standardize with h g
  exact @ThinRow.mono _ _ _ (Fintype.ofFinite _) _ _ _ h 1 σ fun i j => by rw [g]; exact id

lemma Sleek.left_pm {A : ActorMat E} (h : Sleek A) (σ : HPerm (Actor E)) :
    Sleek ((field E).pm σ * A) := by
  have g := NF.pm_mul_apply σ A
  standardize with h g
  exact @ThinRow.mono _ _ _ (Fintype.ofFinite _) _ _ _ h σ⁻¹ 1 fun i j => by rw [←g]; simp

private lemma thin_play {r : Rack} {j : EC.Job E} (a : r.Line j) (t : ℝ)
    (h : Real.log (Nat.card (r.Registry j)) ≤ t) : ThinRow t (Rack.play a) := by
  classical
  refine ThinRow.param ?_ (fun i x => (r.strum j).go (-x) i) ?_
  · exact (Real.log_le_iff_le_exp (by exact_mod_cast Nat.card_pos)).mp h
  · intro i k ne
    rw [Rack.play_eq,Spectral.Shift.row] at ne
    obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    exact ⟨x,(Spectral.Shift.eq ..).mp (by_contra fun e => hx (ite_eq_right e))⟩

lemma sleek_play (a : Line E) : Sleek (play a) := by
  have h : pitchRange E ≤ Q 10000000 := by trop
  standardize with h
  exact thin_play a _ h

variable {u : Roving E}

@[internal,trop_unfold] def touch (E : EC.Env) (p : HPrime) :=
  hlog (field E).dg + Q 10000000 +
    ((field E).adelic + (harborSize:ℝˢ)^2 + sealDepth * p.log)

@[internal] def Encloses (p : HPrime) (u : Roving E) (A : ActorMat E) :=
  ∀ x y, A x y ≠ 0 → ∃ i : Iris E, i.p = p ∧ u i x y ≠ 0

theorem sleek_lift (hp : TestPrime E p) (h : Poised p u)
    (thin : ∀ i : Iris E, i.p = p → Sleek (u i)) :
    ∃ A, Encloses p u A ∧ Seal p u A 1 := by
  have := placeAPI
  have plog : p.log ≤ hlog (master E) := by
    standardize with hp
    exact Real.log_le_log (by exact_mod_cast p.prop.pos) (by exact_mod_cast hp.2)
  have hs : (harborSize:ℝˢ) ≺ Q 100000001 := by unfold harborSize; xrtrop +cash only
  have cost : touch E p ≤ sealCost := by trop [field_rd E]
  have pos : 0 ≤ Q 10000000 := by trop
  have depth : 0 < sealDepth := by xrtrop +cash only
  have one : Varnish E (1 : ActorMat E) := varnish_one E
  obtain ⟨N,hN⟩ : ∃ N, harborSize=N := ⟨_,rfl⟩
  standardize with h thin cost pos depth one hN
  rw [hN] at cost one ⊢
  obtain ⟨A,full,clear,units,close,near⟩ := @stitch _ _ _ _ (Fintype.ofFinite _)
    _ _ N _ depth (fun v => u (Focus.here v)) (fun v w g => congrArg u (Focus.here_eq g))
    (fun v => by
      obtain ⟨f,g,k⟩ := h (Focus.here v) rfl
      exact ⟨f, fun x y => by rw [←focusEmb_norm]; exact g x y,
        fun x y => by rw [←focusEmb_norm]; exact k x y⟩) _ pos (fun v => thin _ rfl)
  refine ⟨A, fun x y ne => ?_, ⟨⟨1,?_,?_⟩, full, fun q hq => ?_⟩, one, ?_⟩
  · obtain ⟨v,e⟩ := close x y ne; exact ⟨_,rfl,e⟩
  · rw [Nat.cast_one]; exact clear.mono cost
  · exact fun q _ => q.prop.not_dvd_one
  · exact ⟨full,fun v => (units _ hq.2 v).2.1,fun v => (units _ hq.2 v).2.2⟩
  · rintro i rfl x y
    specialize near i.emb x y
    rw [show Focus.here i.emb = i by cases i; simp [Focus.here, *]] at near
    let := Fintype.ofFinite ((fun {α : Type} (_ : α) => α) x)
    let := Classical.typeDecidableEq ((fun {α : Type} (_ : α) => α) x)
    rw [Matrix.one_mul,Matrix.sub_apply,←neg_sub,map_neg,norm_neg]
    exact near

end OAI.NumberTheory.RankCircuits.Igneous
