module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared.Music
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.RimAct

/-!
# The score under actor change
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Profile Mosaic Polygon AG
variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word}
  {p : ℕ} [Fact p.Prime]
  {R S : Type} [CommRing R] [CommRing S] [ZeroCast R p] [ZeroCast S p]
  {d : Dock p R} {e : Dock p S}
  {z : d.A} {x x' : P.VertexData d.A}

namespace Dock
variable (d) (σ : Equiv.Perm E)

abbrev pulse : Gauge n E d.A →* Gauge n E d.A := Gauge.shiftMap σ d.F

lemma pulse_pay (k : ℕ) (g : Gauge n E d.A) :
    Gauge.map (d.token k).pay (d.pulse σ g) =
      d.flow k σ (Gauge.map (d.token k).pay g) := by
  ext i j m
  exact (trim_pay p k d.F ((g (σ.symm i)).val j m)).symm

end Dock

namespace Cleared

variable (h : Cleared a z x) (k : ℕ) (σ : Equiv.Perm E)
    (h' : Cleared a z x')
    {t : P.Panel → d.A} (J : P.Actors t) (hz : ∀ i, t i = z)
    (hx : x' = J.act (d.pulse σ) x)
    {B : Type} [CommRing B]
    (g : Gauge n E (d.Slip k)) (f : d.Slip k →+* B)


include hx hz

variable {g' : Gauge n E (d.Slip k)} (hg : g' * Gauge.map (d.token k).pay J.close = g)

include hg

lemma act_root (r : h.Root k σ g) : h'.Root k σ g' := by
  rw [Root] at *
  apply mul_right_cancel (b := Gauge.map (d.token k).pay J.close)
  rw [mul_assoc, ← map_mul, h.tally_act h' _ (fun _ => hz _) J hx,
    map_mul, d.pulse_pay, ← mul_assoc, ← map_mul, hg, r]

lemma brow_act (b : a.Block) :
    (h'.music k σ g' f).brow b *
        send (f.comp (d.token k).pay) (Actors.left (d.pulse σ) (b.val.vertex 0) J b.val.factor) =
      (h.music k σ g f).brow b := by
  have rel : Input.Related z x.input x'.input (fun v => Actors.left (d.pulse σ) v J) :=
    hx.symm ▸ J.related_act (d.pulse σ) z (fun _ => hz _) x
  simp only [music, song, forehead]
  rw [mul_assoc, ← map_mul (send _), h.rim_rel h' rel, map_mul, ← mul_assoc]
  congr 1
  change _ * Gauge.map (f.comp (d.token k).pay) (d.pulse σ J.close) _ = _
  rw [Gauge.map_comp_apply, Dock.pulse_pay, ← Pi.mul_apply, ← map_mul, ← map_mul, hg]

lemma encore_act (hf : f ((d.token k).pay z) = 0) :
    (h.music k σ g f).Encore (h'.music k σ g' f) := by
  let m := f.comp (d.token k).pay
  have mz : m z = 0 := hf
  constructor
  · intro b v
    have rel : Input.Related z x.input x'.input (fun v => Actors.left (d.pulse σ) v J) :=
      hx.symm ▸ J.related_act (d.pulse σ) z (fun _ => hz _) x
    have rel' := related_map rel m
    rw [mz] at rel'
    exact ⟨_, Stave.leaf_rel _ _ rel' b (h.brow_act k σ h' J hz hx g f hg b) v⟩
  · intro i
    let src := Step.Edge.src (J.edge (.inr i))
    let dst := Step.Edge.dst (J.edge (.inr i))
    refine ⟨Gauge.map m dst (), Stave.tail_rel _ _ i (src := Gauge.map m src) ?_ ?_⟩
    · rw [Gauge.matrix_map, Gauge.matrix_map, ← mz, ← hz (.inr i)]
      exact Step.Across.map (J.edge (.inr i)).property m
    · change Gauge.map m (x'.before _) * _ = Gauge.map m _
      rw [← map_mul, hx, Actors.before_act, inv_mul_cancel_right]
      exact congrArg _ (one_mul _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Cleared
