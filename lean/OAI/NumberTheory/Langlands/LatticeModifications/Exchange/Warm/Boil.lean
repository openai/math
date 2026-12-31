module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Carry
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectPipe

/-!
# Boiling the three deals together

By the criterion Heat we get the numerical test conditions of Party.
The bill is the positive-deal mass with paid Y slot.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm

open Pair Party Rink
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
  {x : Hall S} {y : Hall S}
  {ι : Type} {xb : Hall S} {yp : Hall S}
  {τ σ : Type} {d : τ → ℕ} {p : Panel d} {dv : σ → ℕ} {q : Panel dv}
  {t : q.Test} {mx : Mosaic xb q}

namespace Runner

variable (r : Runner x ι mx t)

theorem across (k a i) :
    mx.printArrow t k a i ≫ₐ (r.mount (k+1) a).hom =
      (r.mount k i).hom ≫ₐ r.chain.edge k a i :=
  ((r.mount k i).hom_inv_seq _).symm

theorem cross {A B : S} (f : Mor A B) (k a i) :
    A ◁ₐ mx.printArrow t k a i ≫ₐ f ⊗ₐ (r.mount (k+1) a).hom =
      f ⊗ₐ (r.mount k i).hom ≫ₐ B ◁ₐ r.chain.edge k a i := by
  rw [← tMap_seq, ← tMap_seq, Mor.aid_seq, Mor.seq_aid, across]

theorem epic (Y : S) (k i) :
    (Y ◁ₐ (r.mount k i).hom).Epic :=
  ((tLeft Y).iso (r.mount k i)).hom_epic

theorem bare (Y : S) (k i) :
    (Y ◁ₐ (r.mount k i).hom).push ⊤ = ⊤ := by
  rw [Mor.push_top]
  exact Mor.epic_iff_range.mp (r.epic _ _ _)

end Runner

namespace Heat

open CategoryTheory.Langlands

variable {g : Game x y M ι} {r : Runner x ι mx t} {m : BoothCuts y p}
  {bare : Deal y xb M} {plus : Deal yp xb M}
  {up : Mosaic yp p}
  {i : ∀ j, Mor (yp.wire (up.tile j)) (y.wire (m.mosaic.tile j))}
  (h : Heat g r m bare plus up i)
include h

theorem square (k) :
    bipro.matrix (r.chain.edge k) ≫ₐ bipro.matrix (r.chain.edge (k+1)) = 0 := by
  obtain ⟨_,good⟩ := h.bare_good
  have eq (k) :
      bipro.matrix (mx.printArrow t k) ≫ₐ (bipro.iso (r.mount (k+1))).hom =
        (bipro.iso (r.mount k)).hom ≫ₐ bipro.matrix (r.chain.edge k) :=
    matrix_natural _ _ _ _ (r.across k)
  apply (bipro.iso (r.mount k)).hom_epic.cancel.mp
  rw [Mor.seq_zero, ← Mor.seq_assoc, ← eq, Mor.seq_assoc, ← eq,
    ← Mor.seq_assoc, h.xtest.square good.right, Mor.zero_seq]

theorem maps (j k a b ω) :
    g.d.ker (m.mosaic.tile j) (r.chain.plain k b) ω ≤
      (y.wire (m.mosaic.tile j) ◁ₐ r.chain.edge k a b).pull
        (g.d.ker (m.mosaic.tile j) (r.chain.plain (k+1) a) ω) :=
  send_sends _ _ (r.epic _ k b) (h.xtest.sendsR h.bare_good _ ω k a b)
    (h.login j k b ω) (h.login j (k+1) a ω) (r.cross (aid _) k a b)

theorem x_bare (j) : TestX g Ω r.chain (m.mosaic.tile j) ⊤ := by
  refine send_tight _ (h.xtest.tightR h.bare_good Ω _) (h.login j)
    ?_ (r.cross (aid _))
  simp only [r.bare, AF.sub_top, implies_true]

theorem mass (good : GoodBatch g.d) (j k a) :
    g.d.mass (m.mosaic.tile j) (r.chain.plain k a) Ω =
      bare.mass (m.mosaic.tile j) (mx.tile (t.pt a)) Ω := by
  rw [mass_eq_cost good, mass_eq_cost h.bare_good]
  exact (send_cost _ (h.login j k a) (r.bare ..)).symm

variable [TensorExact S]

theorem loss (gate : Gate (mx.tile (t.pt (base t)))) (j) :
    gateLoss g Ω (r.gate gate) (m.mosaic.tile j) =
      rk ((y.wire (m.mosaic.tile j) ◁ₐ gate.f).pull
        (amp gate.battery (bare.ker (m.mosaic.tile j) _ Ω))) := by
  change rk ((_ ◁ₐ (gate.f ≫ₐ gate.battery ◁ₐ (r.mount 0 (base t)).hom)).pull
    (amp gate.battery (g.d.ker (m.mosaic.tile j) (r.plain 0 (base t)) Ω))) = _
  rw [wl_seq, Mor.seq_pull, pull_amp, h.login]

theorem cut (j k a) :
    (i j ⊗ₐ (r.mount k a).hom).push ⊤ = m.pad j (x.wire (r.plain k a)) := by
  rw [← wl_seq_wr, Mor.seq_push, r.bare, Mor.push_top, BoothCuts.pad,
    ← h.image, (tRight_exact _).sub_range]
  rfl

theorem bill (j k a) :
    charge g Ω m (r.chain.plain k a) j =
      plus.mass (up.tile j) (mx.tile (t.pt a)) Ω := by
  rw [mass_eq_cost h.plus_good]
  exact (send_cost _ (h.enroll j k a) (h.cut ..)).symm

theorem x_cut (j) : TestX g Ω r.chain (m.mosaic.tile j) (m.cut j) :=
  send_tight _ (h.xtest.tightR h.plus_good Ω _) (h.enroll j)
    (h.cut j) (r.cross (i j))

theorem y_cut (k a) : TestY g Ω m (r.chain.plain k a) := by
  intro s
  refine send_tight _ ((h.ytest s).tightL h.plus_good Ω _)
    (fun _ j => h.enroll (s.pt j) k a) (fun _ j => h.cut (s.pt j) k a) ?_
  intro n z j
  rw [← tMap_seq, ← tMap_seq, Mor.aid_seq, Mor.seq_aid, h.edge]

end Heat
end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm
