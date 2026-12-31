module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Chamber
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Hear

/-!
# Mill inputs for pricing

Two kinds: local (meter energy geometry) and global transfer.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT

/-- Energy inputs on the banks. -/
class Mill.Energy (M : Mill) : Prop where
  here (i) : Fine (M.localBank i)
  there (i) : Fine (M.net.b i)

attribute [scoped instance] Mill.Energy.here Mill.Energy.there

/-- Global transfer inputs. -/
structure Mill.Mixture (M : Mill) : Prop extends M.net.Law where
  tensor {X Y : L} (x : M.net.Candidates X) (y : M.net.Candidates Y) :
    M.net.send (fun i => x i ⊗ₑ y i) = M.net.send x ⊗ₑ M.net.send y
  /-- Test by generic point g. The ray-pairing lower bound towards g
  from each target transfers to the same bound on the zoom send, but
  with height/contributing-mass discount. -/
  beam_test {X : L} (g : State M.D.W.gen X) (x : M.net.Candidates X)
      (E J : ℝ) (budget : M.D.W.height g ≤ E)
      (test : ∀ i (s : ℝ), 0 ≤ s →
        s*J ≤ pairing (x i) (M.D.W.sun (M.v i) (dilate s g)))
      (s : ℝ) (hs : 0 ≤ s) :
    s*(J - E/M.net.c) ≤ pairing (M.net.send x) (M.beam (dilate s g))

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
