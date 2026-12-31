module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Follows
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail

/-!
# Uniqueness and pullback of background readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open Scene Shape _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

namespace Scene.MerTune.Reads

variable {Q Q' : Osc F} {s : S.Score Q.B} {u v : (residual S F).MerTune Q}

lemma unique (h : u.Reads s) (k : v.Reads s) : u = v := by
  apply MerTune.ext
  · have h' := h.data.trans k.data.symm
    funext i
    apply Profile.VertexData.ext
    · intro j
      exact Gauge.map_injective WB.witt_injective
        (congrArg (fun z => (z i).before j) h')
    · exact Gauge.map_injective WB.witt_injective (congrArg (fun z => (z i).last) h')
  · funext i
    obtain ⟨g,hg,hg'⟩ := h.close i
    obtain ⟨a,ha,ha'⟩ := k.close i
    rw [← hg', ← ha', Gauge.map_injective Bounded.toLaurent_injective (hg.trans ha.symm)]

lemma map (h : u.Reads s) (f : Osc.Hom Q Q') :
    (u.map f).Reads (s.map f.app.toRingHom) := by
  constructor
  · rw [data_map, Score.data_map, ← h.data, ← Matrices.map_comp, ← Matrices.map_comp]
    congr 2
    exact RingHom.ext (WB.witt_map _ f.bound)
  · intro i
    obtain ⟨g,hg,hg'⟩ := h.close i
    refine ⟨Gauge.map (Bounded.map R.p _ f.bound).toRingHom g, ?_, ?_⟩
    · rw [Score.close_map, ← hg]
      ext; exact Bounded.toLaurent_transport zero_lt_one _ (Transport.one _ f.bound) _
    · rw [close_map, ← hg']
      ext; exact (MF.map_ofBounded _ f.bound _).symm

end Scene.MerTune.Reads

variable {D : CFF.FunctionField R.k} {T U : Finset D.Places} {b : Backdrop S D T}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
  {Γ : CFF.Frame F.K U A} {h : T ⊆ U}
  {B : Type} [NormedCommRing B] [NormedAlgebra F.K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid F.K B] [Nontrivial B]

namespace Backdrop.Reading

variable {u v : (residual S F).MerTune (F.perf A)}

lemma unique (hu : b.Reading Γ h u) (hv : b.Reading Γ h v) : u = v :=
  MerTune.Reads.unique hu hv

lemma pull (hu : b.Reading Γ h u) (f : A →ₐ[F.K] B) :
    b.Reading (Γ.pull f) h (u.map (F.mapPerf f)) := by
  rw [Backdrop.Reading,
    show (F.evalReg D (Γ.pull f) h).toRingHom =
      (F.mapPerf f).app.toRingHom.comp (F.evalReg D Γ h).toRingHom from
        RingHom.ext (F.evalReg_pull D Γ h f),
    Score.map_comp]
  exact MerTune.Reads.map hu _

end Backdrop.Reading

namespace Scene.MerTune.Follows

variable {C : Scene S F} {δ : ℝ} {u : C.MerTune (F.perf A)}

lemma pull (hu : u.Follows b Γ h δ) (f : A →ₐ[F.K] B) :
    (u.map (F.mapPerf f)).Follows b (Γ.pull f) h δ := by
  obtain ⟨_, hr, ha⟩ := hu
  exact ⟨_, hr.pull f, ha.map _⟩

lemma agrees {u₀} (hu : u.Follows b Γ h δ) (hr : b.Reading Γ h u₀) : u.Agrees u₀ δ := by
  obtain ⟨_, hr', ha⟩ := hu
  rwa [hr.unique hr']

lemma mono {ε} (hu : u.Follows b Γ h δ) (le : ε ≤ δ) : u.Follows b Γ h ε :=
  hu.imp fun _ k => ⟨k.1,k.2.mono le⟩

lemma move {C' : Scene S F} {v : C'.MerTune (F.perf A)}
    (hu : u.Follows b Γ h δ) (ha : u.Agrees v δ) :
    v.Follows b Γ h δ :=
  hu.imp fun _ k => ⟨k.1,ha.symm.trans k.2⟩

end Scene.MerTune.Follows

lemma Scene.Path.Follows.pull {C : Scene S F} {δ} {x : C.Path A}
    (hx : x.Follows b Γ h δ) (f : A →ₐ[F.K] B) :
    (x.map f).Follows b (Γ.pull f) h δ :=
  MerTune.Follows.pull hx f

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
