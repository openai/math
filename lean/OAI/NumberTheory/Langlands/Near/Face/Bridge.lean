module

public import OAI.NumberTheory.Langlands.Near.Face
public import OAI.NumberTheory.Langlands.Near.Landing

/-!
# Overlap comparison
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands.FF NearDisc
open scoped Analysis.Langlands.MNA

variable {p n : ℕ} [Fact p.Prime] [Theory] {I : Region} [I.IsBounded]
  {H : Type}
  {J : Region} [J.IsBounded]

namespace Face

/-- Positive power-type maps (including restriction and φ). -/
def Rays (f : Face p I J) : Prop :=
  ∃ l : ℕ, 0 < l ∧ ∀ x, f.map (ice I x) = ice J x ^ l

variable [Group H] [TopologicalSpace H] {T : Trail p n H}
  {f : Face p I J} {u v : Bool}

lemma Rays.clean (h : f.Rays) {S : Samples (summitBase p) H} :
    f.Clean id S := by
  obtain ⟨l,-,e⟩ := h
  intro U x hx
  refine ⟨U,x^l,?_,fun z => by rw [e,id_eq,Pi.pow_apply,map_pow]⟩
  clear e
  induction l with
  | zero => rw [pow_zero]; exact flurry_const 1
  | succ l ih => rw [pow_succ]; exact ih.mul hx

lemma Rays.jet (h : f.Rays) {m X} (j : T.Jet u v m X) :
    T.Jet u v m (f.send id X) := by
  have b {Y} (b : T.Band u v Y) : T.Band u v (f.send id Y) :=
    h.clean.band (fun _ _ => rfl) b
  refine ⟨b j.band,?_⟩
  change T.Deep _ _ _ (f.send id (spin (zest p) X) - _)
  rw [← map_sub]
  obtain ⟨Y,s,e⟩ := j.fixed
  obtain ⟨l,lp,t⟩ := h
  rw [← e, f.send_climb id l (fun _ => t _)]
  exact ((b s).deep _).mono (Nat.le_mul_of_pos_left _ lp)

open Filter Topology

lemma bridge {g : Face p I J} {K} (rail : T.Rail J K)
    (hf : f.Rays) (hg : g.Rays)
    {a : Glass p I} {b : Glass p J} (e : f.map a = b * g.map a)
    {R : ℝ} (rp : 0 ≤ R)
    {x} (hx : T.Stack (I:=I) R u v (a • 1) x)
    {s : Snow p × H} (small : ‖ice J s.1‖*R < 1)
    {y} (t : Tendsto (fun i => see s (x i)) atTop (𝓝 y)) :
    f.map.mapMatrix y = b • g.map.mapMatrix y := by
  have d (i) : T.Deep u v (i+1) (f.send id (x i) - b • g.send id (x i)) := by
    refine rail.compare (hf.jet (hx.jet i)) ((hg.jet (hx.jet i)).smul b) ?_
    rw [map_smul]
    change f.map.mapMatrix (eye (x i)) = b • g.map.mapMatrix (eye (x i))
    rw [hx.center,map_smulAlg,map_smulAlg,map_one,map_one,e,mul_smul]
  have bound (h : Face p I J) : Growth R (fun i => h.send id (x i)) :=
    hx.growth.image zero_le_one (fun _ => by rw [one_mul]; exact send_le ..)
  refine rail.equal d ((bound f).sub ((bound g).smul b)) rp small ?_
  simp only [map_sub,map_smul,see_send,id_eq]
  exact ((f.continuous_matrix.tendsto y).comp t).sub
    (tendsto_const_nhds.smul ((g.continuous_matrix.tendsto y).comp t))

end Face
end OAI.NumberTheory.Langlands.Near
