module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Twist
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FlatArc

/-!
# Flat variation of satellite pairs
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open AlgebraicGeometry.Langlands

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

variable {C : Scene S F}
variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

def bothTune {Q : Osc F} (x y : C.Tune Q) : C.duo.Tune Q
  | (false,i) => x i
  | (true,i) => y i

def bothFrame (x y : C.Framed) : C.duo.Framed
  | (false,i) => x i
  | (true,i) => y i

lemma flat_twice (x y : C.FlatArc A) :
    ∃ z : C.duo.FlatArc A, ∀ p, z.strings p = twice (x.strings p) (y.strings p) := by
  refine ⟨⟨bothTune x.tune y.tune,?_⟩,fun p => funext (by rintro ⟨(_|_),_⟩ <;> rfl)⟩
  obtain ⟨s, hs, u, hx⟩ := x.flat
  obtain ⟨t, ht, v, hy⟩ := y.flat
  refine ⟨min s t,lt_min hs ht,bothFrame u v,Tune.near_iff.mpr ?_⟩
  rintro ⟨(_|_),i⟩
  · exact (hx.mono (Depths.const_mono (min_le_left s t))).box i
  · exact (hy.mono (Depths.const_mono (min_le_right s t))).box i

lemma flat_ply {s : ℝ} (hs : 0 < s) (x : C.FlatArc A)
    {v} (hv : Swell (F.perf A) (.const s) v) :
    ∃ y : C.FlatArc A, ∀ p, y.eval p = ply (x.eval p) ((F.eval p).w ∘ v) := by
  refine ⟨⟨_,(slide_near x.tune (.const hs) hv).flat hs x.flat⟩, fun p => ?_⟩
  exact congrArg Tune.toFramed (slide_map _ (.const hs) hv _)

variable {Q : Osc F}

lemma w_pull (g : Q.Hom F.osc) (a : F.W) :
    g.w (Q.incl.w a) = a := by
  rw [← RingHom.comp_apply, ← Osc.Hom.w_comp, g.comp_incl]; rfl

lemma w_teich (g : Q.Hom F.osc) (a : Q.ball) :
    g.w (WittVector.teichmuller R.p a) = WittVector.teichmuller R.p (g.ball a) :=
  WittVector.map_teichmuller ..

variable {f : Fan S} {e : Season f F} {T : Trait S} {N : Precision S}

lemma flat_sat (h : e.Active T N)
    (x : e.C.FlatArc A) (v : S.Rung → (F.perf A).W) :
    ∃ y : e.C.FlatArc A, ∀ p, y.eval p = sat e (x.eval p) ((F.eval p).w ∘ v) := by
  let u (r) := WittVector.teichmuller R.p (tick e r)
  let w (r) := (F.perf A).incl.w (u r) * v r
  have hd : Shape.Depths.const e.L ≤ gate e :=
    f.le_depths (by exact_mod_cast h.large) h.L_pos.le
  have hw : Swell (F.perf A) (gate e) w := by
    intro r
    exact Ideal.mul_mem_right _ _ ((F.perf A).incl.w_bracket _
      (F.osc.teich_mem_bracket.mpr (norm_tick h r).le))
  obtain ⟨y,hy⟩ := flat_ply h.L_pos x (hw.mono hd)
  refine ⟨y,fun p => (hy p).trans (congrArg (ply _) (funext fun r => ?_))⟩
  simp only [Function.comp_apply,w]
  rw [map_mul,w_pull]; rfl

lemma flat_pinch (f : Fan S) (x : C.Framed) (q : Cable S F)
    (z : (F.perf A).ball) {s : ℝ} (hs : 0 < s) (hz : ‖z‖ ≤ Real.exp (-s)) :
    ∃ y : C.FlatArc A, ∀ p, y.eval p = ply x (pinch f ((F.eval p).ball z) q) := by
  let w (r) := WittVector.teichmuller R.p (z ^ weight f r) * (F.perf A).incl.w (q r)
  have hw : Swell (F.perf A) (.const s) w := by
    intro r
    refine Ideal.mul_mem_right _ _ ((F.perf A).teich_mem_bracket.mpr ?_)
    exact (norm_pow_le' _ (weight_pos r)).trans
      ((pow_le_of_le_one (norm_nonneg _) z.2 (weight_pos _).ne').trans hz)
  obtain ⟨y,hy⟩ := flat_ply hs (.const x) hw
  refine ⟨y, fun p => ?_⟩
  rw [hy,FlatArc.eval_const]
  apply congrArg (ply x)
  funext r
  simp only [Function.comp_apply,w]
  rw [map_mul,w_teich,map_pow,w_pull]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
