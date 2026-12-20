module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Side
public import OAI.NumberTheory.RankCircuits.LT.Geo.LocalRibbon
public import OAI.NumberTheory.RankCircuits.LT.Amp.WeakIwa

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {L H : Type} [CommGroup L] [TopologicalSpace L]
    [Group H] [TopologicalSpace H]

private theorem recode {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [MeasurableSpace H] {μ : Measure H} {χ : H → P} {o : H → H} {i : L →* H}
    {r : L → P} {c} (h : Ribbon μ χ o i r c) {f : P → Q} (cf : Continuous f)
    (inj : Function.Injective f) {r' : L → Q} (eq : ∀ x, f (r x) = r' x) :
    Ribbon μ (f ∘ χ) o i r' c where
  cast_cont := cf.comp h.cast_cont
  orb_cont := h.orb_cont
  inc_cont := h.inc_cont
  rad_cont := (cf.comp h.rad_cont).congr eq
  cast y := by rw [Function.comp_apply,← eq, inj.eq_iff, h.cast]
  stabilizer := h.stabilizer
  charts g := by
    obtain ⟨e,u,d,one,a,b⟩ := h.charts g
    exact ⟨e,u,d,one, fun x hx => (congrArg f (a x hx)).trans (eq _), b⟩

open XL.Auto

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

variable {K : Type} [Field K] [NumberField K]

variable {t : Flight F E}

def Token.radial (q : Token t) (r : Row) (x : (q.loc r).torus) : B E r × B E r :=
  Prod.map (B.map r t.i) (B.map r t.i) (traceDet ((x : GL2 (B F r)) ^ t.d * (q.loc r).mat))

namespace Side

variable (s : Side t K)

def castB (r : Row) (x : GL2 (B K r)) : B E r × B E r :=
  Prod.map (B.map r s.j) (B.map r s.j) (traceDet (bfold (GL2.map (B.map r s.σ)) s.n x))

theorem baseB (r : Row) (x) : B.map r s.j (B.map r s.i x) = B.map r t.i x := by
  ext
  simp
  congr 1
  ext
  simp [s.base]

theorem solvesB_of_cast (q : Token t) (r : Row) {x} (h : s.castB r x = q.radial r 1) :
    ∃ δ, s.SolvesB q r δ := by
  have he : traceDet (bfold (GL2.map (B.map r s.σ)) s.n x) =
      traceDet (GL2.map (B.map r s.i) (q.loc r).mat) := by
    apply Function.Injective.prodMap (B.map_isometry r s.j).injective
      (B.map_isometry r s.j).injective
    rw [← castB,h,Token.radial,traceDet_map]; simp [Prod.map,s.baseB]
  obtain ⟨_,h'⟩ := (s.sailB r).center _ he
  exact ⟨_,h'⟩

private theorem scalar (r : Row) (c) : B.map r s.σ (algebraMap (Ground r) (B K r) c) =
    algebraMap (Ground r) (B K r) c := by ext; simp

variable {q : Token t} {δ} (h : s.Solves q δ)

include h in
theorem fiber_row :
    ∃ D : ℚ, D ≠ 0 ∧ ∀ r,
      Ribbon Measure.haar (s.castB r) (whirl (B.map r s.σ) (GL2.map (B.diag r) δ))
        ((q.loc r).inc (B.map r s.i)) (q.radial r) ‖(D : Ground r)‖ := by
  let d := s.sail.drift h ℚ s.σ.map_rat_algebraMap
  refine ⟨d.vol s.k,d.vol_ne_zero s.kpos,fun r => ?_⟩
  have : JacGround (Ground r) := by cases r <;> dsimp [Ground] <;> infer_instance
  have : VectorJac (Ground r) := by cases r <;> dsimp [Ground] <;> infer_instance
  let e := (s.sailB r).drift (s.solves_block h r) (Ground r) (s.scalar r)
  have eq : ((d.vol s.k : ℚ) : Ground r) = e.vol s.k := by
    rw [← eq_ratCast (algebraMap ℚ (Ground r))]
    let b := Module.finBasis ℚ K
    refine d.map_vol e _ (B.diag r).mapMatrix.toAddMonoidHom ?_ ?_
      (b.matrix _ _) ((B.basis r b).matrix _ _) ?_ s.k
    · exact map_bend _ _ _ (fun x => (B.map_diag ..).symm)
    · intro c x
      ext i j
      simp [RingHom.mapMatrix_apply, B.diag_qsmul]
    · rintro ⟨i,j,k⟩
      simp [Module.Basis.matrix_apply, RingHom.mapMatrix_apply, B.basis_apply]
  rw [eq]
  have emb := (B.map_isometry r s.j).isEmbedding
  refine recode ((s.sailB r).ribbon (B.map_isometry _ _).isEmbedding (B.continuous_map ..)
    (s.solves_block h r) (s.scalar r) s.kpos Measure.haar)
    (emb.continuous.prodMap emb.continuous) (emb.injective.prodMap emb.injective) ?_
  intro x
  simp only [traceDet_map, Token.radial,s.kn,Prod.map,s.baseB]

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
