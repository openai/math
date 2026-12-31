module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Clad
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button
import OAI.NumberTheory.Langlands.Witt.Adic

/-! # Same foam implies mixed congruence -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall UFrame Filter _root_.CategoryTheory
open scoped Ultra Pallet

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

attribute [local instance] perfAO
open Shape

open _root_.Topology _root_.WittVector

lemma level_mul {d} {n} {x : F.W} (hx : x ∈ F.mixed d n) :
    R.p * x ∈ F.mixed d (n+1) := by
  obtain ⟨a,u,b,v,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp v
  refine Submodule.mem_sup.mpr ⟨_, Ideal.mul_mem_left _ (R.p : F.W) u, (R.p:F.W)^(n+1)*c, ?_, ?_⟩
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
  · rw [pow_succ',mul_assoc,mul_add]


abbrev wg {A B : R.Alg} (f : A ⟶ B) := WittVector.map (p := R.p) f.hom.toRingHom

lemma foam_mixed (n : ℕ) (a : WittVector R.p (PowAlg I F.ring))
    (h : wg (U.ult _ ≫ T.vO) a = 0) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ᶠ i in U.f, wg (proj _ i) a ∈ F.mixed δ n := by
  have : Nonempty I := ⟨(Eventually.of_forall (f := U.f) (fun _ => trivial)).exists.choose⟩
  have : CharP (PowAlg I F.ring) R.p :=
    charP_of_injective_algebraMap (algebraMap R.k _).injective _
  induction n generalizing a with
  | zero => exact .of_forall fun _ => .of_forall fun i =>
      Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr (by rw [pow_zero]; exact one_dvd _))
  | succ n ih =>
    have e : T.drip (a.coeff 0) = 0 := by
      have g := congrArg (fun w => w.coeff 0) h
      rw [wg,map_coeff,zero_coeff] at g
      exact g
    have hteich : wg (U.ult _ ≫ T.vO) (teichmuller R.p (a.coeff 0)) = 0 := by
      rw [wg,map_teichmuller]
      change teichmuller _ (T.drip _) = 0
      rw [e]; simp
    obtain ⟨b,k⟩ := Witt.p_dvd_sub a
    have k' := congrArg (wg (U.ult _ ≫ T.vO)) k
    rw [map_sub,h,hteich,sub_zero,map_mul,map_natCast] at k'

    have g := (T.reduce_zero (U.cls (a.coeff 0))).mp e
    rw [F.vIn_cls,F.faint_cls] at g
    obtain ⟨c,l,g⟩ := g
    filter_upwards [ih b (eq_zero_of_p_mul_eq_zero _ ((mul_comm ..).trans k'.symm)),
      continuous_id'.neg.rexp.continuousAt.eventually (le_mem_nhds (by simpa using l))]
      with d m hd
    filter_upwards [m,g] with i hi gi
    have q := congrArg (wg (proj F.ring i)) k
    rw [map_sub,map_mul,map_natCast] at q
    rw [sub_eq_iff_eq_add] at q
    rw [q]
    refine Ideal.add_mem _ (level_mul hi) (Submodule.mem_sup_left ?_)
    rw [wg,map_teichmuller]
    exact F.osc.teich_mem_bracket.mpr (gi.trans hd)


private lemma foam_gauge {m : ℕ} {E : Type} [Finite E] (n : ℕ)
    (a b : Gauge m E (WittVector R.p (PowAlg I F.ring)))
    (h : Gauge.map (wg (U.ult _ ≫ T.vO)) a = Gauge.map (wg (U.ult _ ≫ T.vO)) b) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ᶠ i in U.f, Gauge.Congr (F.mixed δ n)
      (Gauge.map (wg (proj _ i)) a) (Gauge.map (wg (proj _ i)) b) := by
  simp only [Gauge.congr_iff,eventually_all]
  intro e j k
  have t := foam_mixed T n (Gauge.matrix a e j k - Gauge.matrix b e j k) (by
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun z => Gauge.matrix z e j k) h)
  simp_rw [map_sub] at t
  exact t

open Scene
variable {C' : Scene S F}

lemma foam_dataMod {x : I → C.Tune F.osc} {y : I → C'.Tune F.osc} (n : ℕ)
    (eq : foam T (fun i => (x i).toFramed) = foam T (fun i => (y i).toFramed)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ᶠ i in U.f, (x i).DataMod (y i) (F.mixed δ n) := by
  let a := S.full (rawPack (fun i => (x i).toFramed.pilot.data))
  let b := S.full (rawPack (fun i => (y i).toFramed.pilot.data))
  have h : Matrices.map (wg (U.ult _ ≫ T.vO)) a = Matrices.map (wg (U.ult _ ≫ T.vO)) b := by
    unfold a b wg
    rw [← full_map,← full_map]
    exact congrArg _ eq
  have h₀ : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ᶠ i in U.f, ∀ j,
      (∀ k, Gauge.Congr (F.mixed δ n)
        ((Matrices.map (wg (proj _ i)) a j).1 k)
        ((Matrices.map (wg (proj _ i)) b j).1 k)) ∧
      Gauge.Congr (F.mixed δ n)
        (Matrices.map (wg (proj _ i)) a j).2 (Matrices.map (wg (proj _ i)) b j).2 := by
    simp only [eventually_all,eventually_and]
    exact fun j => ⟨fun k => foam_gauge T n _ _ (congrArg (fun z => (z j).1 k) h),
      foam_gauge T n _ _ (congrArg (fun z => (z j).2) h)⟩
  refine h₀.mono fun δ t => t.mono fun i g => ?_
  unfold a b wg at g
  rw [← full_map,← full_map,rawPack_proj,rawPack_proj,Framed.pilot_full,Framed.pilot_full] at g
  exact ⟨fun j => (g j).1,fun j => (g j).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
