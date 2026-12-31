module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.ValidStage

/-!
# Closure properties of Legal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {I : Type}

namespace Legal

variable {L : Type}

section
variable [Lattice L] [Ranked L] {A : Label D I → RMap L}

private theorem swap {f g : RMap L} (c : Commute f g) (u) :
    g.pre (f.pre u) = f.pre (g.pre u) :=
  congrArg (fun m : RMap L => m.pre u) c.eq

theorem pre {x} (v : Legal x A) (f : RMap L) (c : ∀ p, Commute f (A p)) :
    Legal (f.pre x) A where
  mono p q i j h := by
    rw [swap (c _),swap (c q)]
    exact f.pre_mono (v.mono p q i j h)
  zero p h := by rw [swap (c _),v.zero p h]
  rev p := by rw [swap (c _),swap (c p),v.rev p]
  add _ _ _ _ _ _ _ := by rw [swap (c _),swap ((c _).mul_right (c _)),v.add]
  triangle p q r i j k h n y g := by
    rw [swap ((c r).pow_right _),← f.gc]
    exact v.triangle p q r i j k h n _ (fun l => by
      rw [f.gc,← swap (((c p).pow_right _).mul_right ((c q).pow_right _))]
      exact g l)

end


variable [CompleteLattice L] [Ranked L] {A : Label D I → RMap L}

theorem meet {J} {x : J → L} (v : ∀ a, Legal (x a) A) : Legal (⨅ a, x a) A where
  mono p q i j h := by
    rw [(A p).gc.u_iInf,(A q).gc.u_iInf]
    exact iInf_mono fun a => (v a).mono p q i j h
  zero p h := by
    rw [(A p).gc.u_iInf]
    exact iInf_congr fun a => (v a).zero p h
  rev p := by
    rw [(A p.rev).gc.u_iInf,(A p).gc.u_iInf]
    exact iInf_congr fun a => (v a).rev p
  add _ _ _ _ _ _ _ := by
    rw [(A _).gc.u_iInf,(A _ * A _).gc.u_iInf]
    exact iInf_congr fun a => (v a).add ..
  triangle p q r i j k h n y g := by
    rw [(A r ^ _).gc.u_iInf]
    exact le_iInf fun a => (v a).triangle p q r i j k h n y
      (fun l => (g l).trans (RMap.pre_mono _ (iInf_le _ a)))

end Legal
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
