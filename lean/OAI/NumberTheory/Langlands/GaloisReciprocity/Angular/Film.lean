module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Studio
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Coarse residue for the negative hinge
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


namespace Jig
variable {p : c.Plan} {w : f.Paint p} {y : YKit c.r} (j : Jig F C w y)
include j

def jitter : Pos.Noise (Z p.n c.r) where
  D := y.Noise
  jitter := ⟨fun d i ↦ y.jitter d i, by
    intro a b h
    obtain ⟨u⟩ := (inferInstance : Nonempty (y.Y p.n))
    exact j.fine.read_injective u (congrArg (fun digit => y.shift digit u) h)⟩

def fog : S.Flag (y.frame p.n) :=
  stack (C.thermal y.outer p.u) (hum C p.u j.jitter)

def film : S.Flag (y.frame p.n) :=
  C.thermal _ (-p.u) + j.fog

variable [Noise.Channels]

lemma fog_sounds : Sounds C p.u j.fog y.read :=
  (sounds_hum ..).rightStack j.climate _ j.u_pos.le

lemma film_dist : dist j.film 0 ≤ c.M^20*p.error := by
  have h := j.big.noise_cost j.mesh.good
  have a : bulk y.Noise ≤ c.M^32*c.T*p.J := by
    tropical [h,p.J_one,j.big.stock,bulk_nonneg y.Noise]
  rw [film, ← j.climate.thermal_zero, ← neg_add_cancel p.u, j.climate.thermal_add]
  apply (dist_sum_left ..).trans
  rw [fog, ← stack_thermal j.climate]
  apply (dist_sum_left ..).trans
  rw [Rack.dist_run]
  exact j.hum_bias j.jitter a

lemma film_tail : Tail j.film (c.M^30) :=
  ((Inn.add j.climate (show Inn C _ from ⟨_,rfl⟩) j.fog_sounds.inn).tail j.climate).mono
    (by change 4 * dist j.film 0 ≤ _
        tropical [dist_nonneg (x := j.film) (y := 0),j.film_dist,j.err_one,j.error_pos,j.big.start])


/-- Relative location hint (no outer offset). -/
def hint (_ : Jig F C w y) (a : y.frame p.n) : Vec c.r :=
  atPoint (y.coarse a).2

omit [Noise.Channels] in
lemma hint_close (a : y.frame p.n) (i : Fin c.r) :
    p.n * |j.hint a i - atPoint a.2 i| ≤ exp (c.k*c.T) := by
  have h := j.fine.coarse_point a i
  rw [YKit.point, YKit.point, j.fine.coarse_box, add_sub_add_left_eq_sub] at h
  refine h.trans ?_
  rw [← exp_nat_mul]
  exact exp_le_exp.mpr (by tropical unfold [Tempo.M,Tempo.L] [j.big.stock,c.cast_k])

lemma film_steady (A : Alphabet) (hA : bulk A ≤ exp (2*c.T))
    (g : Vec c.r → Equiv.Perm A) :
    let a := S.run (.left _ A) j.film
    dist a (rename (steer (fun z => g (j.hint z))) a) ≤ c.k / √c.T := by
  dsimp only
  rw [← stack_zero, ← j.climate.thermal_zero, ← neg_add_cancel p.u,
    j.climate.thermal_add, film, stack_add, stack_thermal j.climate,
    rename_sum, rename_thermal j.climate]
  apply (dist_sum_left ..).trans
  have h := j.fog_sounds.leftStack j.climate A j.u_pos.le
  apply le_trans _ j.pack_fee
  refine j.fast h (h.rename j.climate _) ?_ ?_
  · let e := Equiv.prodComm A (y.frame p.n)
    refine ⟨e.trans ((steer fun z => g (j.hint z)).trans e.symm), ?_⟩
    refine (j.fine.coarse_read.snd.equiv
      ((e.symm.prodCongr (.refl _)).trans (.prodAssoc ..))).imp ?_
    rintro ⟨⟨a,b⟩,u⟩ (he : y.coarse (y.read a u) = y.coarse a)
    refine ⟨u,Prod.ext ?_ rfl⟩
    change g (j.hint (y.read a u)) b = g (j.hint a) b
    simp only [hint, he]
  · rw [bulk_prod]
    change bulk A + bulk (y.frame p.n) ≤ _
    rw [two_mul,exp_add] at hA
    tropical [hA,j.grid_huge,bulk_nonneg A, bulk_nonneg (y.frame p.n), j.big.stock]

end Jig

variable {p : c.Plan} {w : f.Paint p} {y : YKit c.r} {V : Alphabet}

/-- Data for negative probe. -/
structure Bow (F : Surface K S) (C : Climate S) (w : f.Paint p) (y : YKit c.r)
    (V : Alphabet) where
  jig : Jig F C w y
  digit : V → Fin p.J → ℤ
  γ : Fin p.J → ℝ
  bins : BinKit p.N
  small (x i) : |(digit x i : ℝ)| ≤ p.N / exp c.L ^ 100
  bin_cost : bulk (Fin c.d → Fin p.J → bins.Bin) ≤ c.M^32*c.T*p.J
  estimates : Neg.Estimates y p.n bins c.L w.ω γ
  size : bulk V ≤ 2 * p.width

namespace Bow
variable (d : Bow F C w y V)

def time (x : V) : ℝ := ∑ i, d.γ i * d.digit x i

lemma make (j : Jig F C w y) {u : V → ℝ} (hu : Negative c.k c.T p.N p.J V u) :
    ∃ d : Bow F C w y V, u = d.time := by
  obtain ⟨digit,γ,hv,hg,he⟩ := hu.linear
  obtain ⟨B,hB,h⟩ := j.mesh.neg j.scale p.ok.power
  refine ⟨⟨j,digit,γ,B,fun x i ↦ ?_, j.big.bin_cost p hB,
    h j.paint.tone (fun i => (hg i).trans j.little),?_⟩,funext he⟩
  · rw [div_eq_mul_inv]
    exact (hv _ _).trans (by gcongr; exact j.little)
  · simpa [bulk, Tempo.Plan.width, mul_assoc] using hu.size

abbrev tape (_ : Bow F C w y V) := V.prod p.mask
abbrev grid (_ : Bow F C w y V) := y.frame p.n
abbrev roll := d.tape.prod d.grid

lemma tape_bulk : bulk d.tape ≤ c.M^10*p.width := by
  rw [tape, bulk_lab]
  tropical [d.size,d.jig.mask_bulk,d.jig.big.stock,p.width_one d.jig.big.T_one,
    bulk_nonneg V, bulk_nonneg p.mask]

def hover (u : Vec c.r) : Equiv.Perm d.roll :=
  steer fun x => steer fun _ => Equiv.addRight (-col p.n u (d.time x.1))

lemma hover_apply (u : Vec c.r) (a : d.roll) :
    d.hover u a = (a.1, Neg.literal y d.γ u (d.digit a.1.1) a.2) := rfl

/-- Auxiliary shear. -/
def lift (P : Packet p.N c.d) : Equiv.Perm d.roll :=
  steer fun x => steer fun _ => Equiv.addRight (fun i =>
    -(⌊(p.n : ℝ) * Neg.amount w.ω d.γ P x.2 i⌋ : ZMod p.n))

lemma lift_apply (P : Packet p.N c.d) (a : d.roll) :
    d.lift P a = (a.1, Neg.shear y w.ω d.γ P a.1.2 a.2) := rfl

def turn (U : Vec c.r → Vec c.r) : Equiv.Perm d.roll :=
  steer fun _ => (y.rot U).symm

def lit (i : f.Pane f.positive.flip b) : Equiv.Perm d.roll :=
  d.hover (f.v _ _ i)

def gate (i : f.Pane f.positive.flip b) : Equiv.Perm d.roll :=
  d.hover ((w.packet _ _ i).B w.ω)

end Bow

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
