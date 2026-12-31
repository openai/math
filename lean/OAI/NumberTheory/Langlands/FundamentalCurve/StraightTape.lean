module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
public import OAI.NumberTheory.Langlands.LevelAPI
public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.ArtinWitness
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

/-!
# Straight levels indexed by Lie quotients; transporting tape witnesses

Paper 2. Many results on straight levels (over valid B and tower T)
are phrased at `q : LieQuotient T.K`. This means working up to
isomorphism. For *any* straight `m`, `T.index m` is a choice of
such `q`; `Straight.exists_tape` gives all of:

* the group isomorphism;
* compatibility of displacements up to sparse omission (so also
  at every common retained prime);
* agreement of horizontal system and action;
* **tape** witnesses carry to compatible witnesses, by relabeling.
  This does not change the underlying tape or even kernel cuts, up to
  transporting profile argument.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections TimeGroup Function

class ModelAPI : Prop extends TransitionAPI, ArtinLevelAPI, Tape.Label.ArtinAPI

namespace Tower

variable {B : Base} {T : Tower B} {G : Type} [Group G] [TopologicalSpace G]
  [IsCompactLie G] [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G}

/-- Straight levels are untwisted over their Lie index. -/
theorem Straight.exists_map [T.Valid] (hs : T.Straight m) (hm : m.IsLevel) :
    ∃ e : G ≃ₜ* (T.index m).G, m.Transition (T.motion (T.index m)) (map e) := by
  obtain ⟨f,g,hf,hg,hfg,hgf⟩ := T.skew_iso hm
  let e : G ≃ₜ* (T.index m).G :=
    { toFun := compactPart f
      invFun := compactPart g
      map_mul' := map_mul _
      continuous_toFun := map_continuous _
      continuous_invFun := map_continuous _
      left_inv := by
        intro x
        change ((compactPart g).comp (compactPart f)) x = x
        rw [← hf.toTimePreserving.compactPart_comp,hfg]
        rfl
      right_inv := by
        intro x
        change ((compactPart f).comp (compactPart g)) x = x
        rw [← hg.toTimePreserving.compactPart_comp,hgf]
        rfl }
  exact ⟨e,(hs.transition_eq_map (T.straight_motion _) hm hf) ▸ hf⟩

section
variable [B.R.NeutralTensor]

structure TapeIso (T : Tower B) (m : PrimeMotion B.P G)
    (q : LieQuotient T.K) (e : G ≃ₜ* q.G) : Prop where
  transition : m.Transition (T.motion q) (map e)
  cuts : m.D = (T.motion q).D.comp (map e).toMonoidHom
  tape {r} {t : Tape B.P r} {l : t.Label G} :
    t.Full → l.Phase m →
    (Level.lie q).IsTape (l.post e) ∧
    ∀ w A, (l.post (e : G →ₜ* q.G)).kernel w A = l.kernel w (A.pull e)

end


section

open _root_.MeasureTheory

variable [B.Valid] {H : Type} [Group H] [TopologicalSpace H]
  [IsCompactLie H] [MeasurableSpace H] [BorelSpace H] (e : G ≃ₜ* H)
  {r} {t : Tape B.P r} {l : t.Label G}

private lemma separation (hl : l.Phase m) : (l.post e).Separation := by
  intro K U hK hU h
  obtain ⟨δ,p,b⟩ := hl.separation (e ⁻¹' K) (e ⁻¹' U)
    (hK.isClosed.preimage e.continuous).isCompact (hU.preimage e.continuous)
    (Set.preimage_mono h)
  refine ⟨δ,p,fun x hx xδ => ?_⟩
  obtain ⟨c,d,b'⟩ := b x hx xδ
  refine ⟨c,d,fun X hx => ?_⟩
  obtain ⟨f,hf⟩ := b' X hx
  let j : G →ₜ* H := e
  let g := f.pull (e.symm : H →ₜ* G)
  have ge : g.pull j = f := by
    ext ⟨t,a⟩
    change f (t,e.symm (e a)) = _
    rw [e.symm_apply_apply]
  change ∃ f, (l.post j).IsSeparator _ K U _ f
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl.label.regular_post hl.tape j e.surjective, ge]; exact hf.regular
  · exact hf.lsc.comp (map_continuous (map (e.symm : H →ₜ* G)))
  · rintro ⟨t,a⟩
    obtain ⟨a,rfl⟩ := e.surjective a
    have k := hf.le (t,a)
    rw [← ge] at k
    exact k
  · rintro ⟨t,a⟩
    obtain ⟨a,rfl⟩ := e.surjective a
    have k := hf.upper (t,a)
    rw [← ge] at k
    exact k
  · rw [hl.label.qdeg_post hl.tape j e.surjective, ge]
    exact hf.cost

lemma post_phase (hl : l.Phase m) : (l.post e).Phase (m.map e) where
  tape := hl.tape
  motion := ⟨hl.motion.places, hl.motion.sparse,
    fun hp => e.continuous.comp (hl.motion.continuous hp),
    fun p => e.continuous.measurable.comp (hl.motion.measurable p)⟩
  label := hl.label.post (e : G →ₜ* H) e.surjective
  separation := separation e hl
  subset := hl.subset
  localAt {p} hp := by
    refine ⟨fun X w _ _ s hab hs =>
      (hl.localAt hp).disjoint X w hab (e.continuous.measurable hs), ?_⟩
    intro j X Y w a b s ν k hs
    have z := (hl.localAt hp).cross w ν k (show MeasurableSet (e ⁻¹' s) from e.continuous.measurable hs)
    have d : ((· * m.h p ν ^ j) ⁻¹' (e ⁻¹' s)) =
        e ⁻¹' ((· * (e (m.h p ν)) ^ j) ⁻¹' s) := by
      ext; simp
    rw [d] at z
    exact z
  horizon := by
    have q : (m.map e).measure = fun p => (m.measure p).map e := by
      funext p
      by_cases hp : p ∈ m.retained
      · rw [(m.map e).measure_of_mem hp,m.measure_of_mem hp,
          (m.map e).law_eq_map p (e.continuous.measurable.comp (hl.motion.measurable p)).aemeasurable,
          m.law_eq_map p (hl.motion.measurable p).aemeasurable]
        exact (Measure.map_map e.continuous.measurable (hl.motion.measurable p)).symm
      · rw [(m.map e).measure_of_notMem hp,m.measure_of_notMem hp, Measure.map_zero]
    unfold PrimeMotion.Horizon; rw [q]
    exact HorizonLaw.map hl.horizon (e : G →ₜ* H) e.surjective

end

variable [ModelAPI] [B.Valid] [T.Valid]

lemma tapeIso_of_transition {q : LieQuotient T.K} {e : G ≃ₜ* q.G}
    (hm : m.IsLevel) (he : m.Transition (T.motion q) (map e)) :
    T.TapeIso m q e := by
  refine ⟨he, ?_, ?_⟩
  · exact (he.quotient hm (T.isLevel _)).eq_comp_of_injective
      (fun _ _ h => Prod.ext (congrArg (Prod.fst : TimeGroup q.G → _) h)
        (e.injective (congrArg Prod.snd h)))
  · intro r t l ht hl
    obtain ⟨t',l',hf',hp'⟩ := hm.exists_witness
    obtain ⟨π,hπ⟩ := T.exists_proj hm
    have hx := hπ.trans (show m.Transition (m.map e) (map e) from
      ⟨TimePreserving.map _, .of_forall fun _ _ => rfl⟩)
    rw [(hπ.trans he).unique (T.proj_motion _)] at hx
    refine ⟨(Level.isTape_lie _).mpr
      ⟨ht,_,(post_phase e hp').isLevel hf',hx,post_phase e hl⟩,?_⟩
    exact hl.label.kernel_post hl.tape (e : G →ₜ* q.G) e.surjective

theorem Straight.exists_tape (hs : T.Straight m) (hm : m.IsLevel) :
    ∃ e, T.TapeIso m (T.index m) e := by
  obtain ⟨e,he⟩ := hs.exists_map hm
  exact ⟨e,tapeIso_of_transition hm he⟩

lemma Proj.tapeIso {f : T.K →ₜ* G} (hf : T.Proj m (map f)) (hm : m.IsLevel)
    {q : LieQuotient T.K} {e : G ≃ₜ* q.G} (h : (e : G →ₜ* q.G).comp f = q.proj) :
    T.TapeIso m q e :=
  tapeIso_of_transition hm ((hf.transition_iff (T.proj_motion _) hm _).mpr
    (show map ((e : G →ₜ* q.G).comp f) = _ by rw [h]))

end Tower

namespace ModelAPI

variable [ModelAPI] {B : Base} [B.Valid] (T : Tower B) [T.Valid]

theorem straight {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G}
    {f : T.K →ₜ* G} (hf : T.Proj m (map f)) (hm : m.IsLevel)
    {q : LieQuotient T.K} (hq : q.kernel = f.toMonoidHom.ker) :
    ∃ e, T.TapeIso m q e := by
  have eq : q = T.index m := LieQuotient.ext (by
    rw [hq,T.index_kernel,(T.proj_proj hm).unique hf, compactKer_map])
  exact eq.symm ▸ Tower.Straight.exists_tape ⟨_,hf⟩ hm

theorem artin_iso (F : GField) :
    ∃ e, T.TapeIso (B.artin F) (LieQuotient.artin T.K F) e :=
  straight T (T.proj_artin F) (ArtinLevelAPI.level B F) (LieQuotient.kernel_artin ..)

theorem artin {F : GField} {r : ℝ} {t : Tape B.P r} {l : t.Label F.G} (h : l.Artin F) :
    ∃ e : F.G →ₜ* (LieQuotient.artin T.K F).G, Function.Bijective e ∧
      (Tower.Level.lie (LieQuotient.artin T.K F)).IsTape (l.post e) := by
  obtain ⟨e,h₀⟩ := artin_iso T F
  exact ⟨e,e.bijective,(h₀.tape h.full h.phase).1⟩

end ModelAPI
end OAI.NumberTheory.Langlands.FundamentalCurve
