module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Film
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Negative operands and winding circuit
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


section
variable {A B D : Alphabet} {t : ℝ}

/-- Adding side information allows controlled permutations. -/
lemma tag_shear (h : C.Valid) {p : Port A D} {q : Port B D} (hp : q.Apart p)
    (r : Port A D) (g : B → Equiv.Perm A)
    (hr : ∀ x, r.get x = g (q.get x) (p.get x))
    (ht : 0 ≤ t) :
    C.tag q t + C.tag r t = C.tag q t + C.tag p t := by
  let u := (pull (steer g)).trans hp.pair
  have h1 : C.tag q t = C.tag ((Port.left _ _).trans u) t :=
    h.tag_eq_hot ht (fun _ _ ↦ Iff.rfl)
  have h2 : C.tag r t = C.tag ((Port.right _ _).trans u) t :=
    h.tag_eq_hot ht (fun x y ↦ by rw [hr x, hr y]; rfl)
  rw [← h.tag_joint hp, h1, h2, C.tag_trans, C.tag_trans,
    ← Rack.run_add, ← h.thermal_prod]
  change C.tag u t = _
  exact h.tag_eq_hot ht (fun x y ↦ (steer g).injective.eq_iff)
end

namespace Bow

variable {p : c.Plan} {w : f.Paint p} {y : YKit c.r} {V : Alphabet}

variable (d : Bow F C w y V)

def digits (v : V) : W p.N c.d p.J := fun _ i => d.digit v i

def tagPort (P : Packet p.N c.d) : Port p.mask d.tape where
  get x := (x.2 : W p.N c.d p.J) - (dye P.β).symm (d.digits x.1)
  put x a := (x.1, (a : W p.N c.d p.J) + (dye P.β).symm (d.digits x.1))
  get_put := by simp
  put_get := by simp
  put_put _ _ _ := rfl

lemma tagPort_get (P : Packet p.N c.d) (x : d.tape) :
    (d.tagPort P).get x = Neg.mask P x.2 (d.digit x.1) := rfl

def q (P : Packet p.N c.d) : S.Flag d.tape :=
  C.tag (d.tagPort P) p.u

private def booth : Port (p.mask.prod p.mask) (p.mask.prod d.tape) where
  get x := ((x.1 : W p.N c.d p.J) + d.digits x.2.1, x.2.2)
  put x a := ((a.1 : W p.N c.d p.J) - d.digits x.2.1, x.2.1, a.2)
  get_put := by simp
  put_get := by simp
  put_put _ _ _ := rfl

private lemma patch (P : Packet p.N c.d) :
    C.tag (.left p.mask d.tape) p.u + S.run d.booth (C.tag P.graph p.u) =
    C.tag (.left p.mask d.tape) p.u + S.run (.right _ _) (d.q P) := by
  rw [q, ← C.tag_trans, ← C.tag_trans]
  let g (a : W p.N c.d p.J) := (dye P.β).toEquiv.trans (Equiv.subLeft a)
  refine tag_shear d.jig.climate ?_ _ g (fun x => ?_) d.jig.u_pos.le
  · intro z a b
    rfl
  · change (x.1 : W p.N c.d p.J) + d.digits x.2.1 - dye P.β x.2.2 =
      x.1 - dye P.β ((x.2.2 : W p.N c.d p.J) - (dye P.β).symm (d.digits x.2.1))
    rw [map_sub, AddEquiv.apply_symm_apply]
    abel

include d in
lemma mask_tail {A : Alphabet} (l : Port p.mask A) :
    Tail (C.tag l p.u) (c.M^100) ∧ Tail (C.tag l (-p.u)) (c.M^100) := by
  have hb : bulk p.mask ≤ c.M^10*p.width := by
    tropical [d.jig.mask_bulk,p.width_one d.jig.big.T_one,d.jig.big.start]
  have hu : |p.u| ≤ 2*p.u := by rw [abs_of_pos d.jig.u_pos]; tropical [d.jig.u_pos]
  have h : c.M^10 ≤ c.M^100 := by tropical [d.jig.big.start]
  exact ⟨(d.jig.mask_hot l).mono h, (d.jig.tail_tag_of_bulk l hb (by rwa [abs_neg])).mono h⟩

lemma circuit : Circuit C w (fun i : f.Pane s b ↦ d.q (w.packet _ _ i)) := by
  refine ⟨_, .right _ _, d.booth, _, _,
    (d.mask_tail (.left _ _)).1, (d.mask_tail (.left _ _)).2, fun i ↦ ?_⟩
  rw [add_comm (S.run d.booth _), d.patch, peel d.jig.climate (Port.apart _ _)]

def cool : S.Flag d.tape := C.tag (.right _ _) (-p.u)
def warm : S.Flag d.tape := C.tag (.right _ _) p.u
def base : S.Flag d.tape := C.thermal _ (-p.u)
def aim : S.Flag d.tape := C.tag (.left _ _) (-p.u)


lemma final_eq (P : Packet p.N c.d) :
    d.base + d.q P + d.cool + d.warm = d.aim := by
  let l := (d.tagPort P).piece
  have hl : l.port = d.tagPort P := Port.piece_port _
  have ht : C.thermal d.tape (-p.u) + d.q P = C.tag l.compl.port (-p.u) := by
    rw [q, ← hl, d.jig.climate.tag_via_compl l.compl, neg_neg]
    rfl
  have hc : d.cool = C.tag l.port (-p.u) := by
    rw [hl]
    refine d.jig.climate.tag_eq_cold (neg_nonpos.mpr d.jig.u_pos.le) ?_
    rintro ⟨v,a⟩ ⟨z,b⟩
    rw [Port.orbit_right]
    change v = z ↔ (v, _) = (z, b)
    simp [tagPort]
    rintro rfl
    simp
  have h2 : C.tag l.compl.port (-p.u) + d.cool = d.base := by
    rw [hc, add_comm, ← d.jig.climate.tag_joint l.apart, l.apart_pair]
    exact d.jig.climate.run_thermal_gate ..
  rw [base, ht, h2, base, warm, aim]
  have := d.jig.climate.tag_via_compl (EN.Piece.fst V p.mask) (-p.u)
  rw [neg_neg] at this
  exact this.symm


abbrev bucket := Lab.ofFinite (Fin c.d → Fin p.J → d.bins.Bin)
abbrev rest := Lab.ofFinite (Fin c.d → Fin p.J → d.bins.Rest)

def binPort (P : Packet p.N c.d) : Port d.bucket d.tape :=
  let e := (Equiv.arrowCongr (.refl (Fin p.J)) d.bins.split).trans
    (.arrowProdEquivProdArrow ..)
  let e' := (Equiv.arrowCongr (.refl (Fin c.d)) e).trans (.arrowProdEquivProdArrow ..)
  let g : p.mask.Gate (d.bucket.prod d.rest) :=
    ⟨(dye P.β).toEquiv.trans e', trivial⟩
  ((Port.left _ _).trans g.symm.port).trans (.right _ _)

lemma binPort_get (P : Packet p.N c.d) (x : d.tape) :
    (d.binPort P).get x = Neg.bin d.bins P x.2 := rfl

lemma bucket_huge : bulk d.bucket ≤ exp c.T ^ 2 := by
  refine d.bin_cost.trans ?_
  tropical unfold [Tempo.Plan.width] [d.jig.big.stock,p.width_T,p.J_one,p.T_N]

def spark (P : Packet p.N c.d) : S.Flag d.tape :=
  d.base + C.tag (d.binPort P) p.u

lemma bin_score : p.u * √(bulk d.bucket) ≤ c.M^16*p.error :=
  d.jig.big.cost_score p d.bin_cost

lemma spark_bias (P : Packet p.N c.d) :
    dist (d.spark P) d.base ≤ c.M^16*p.error := by
  refine (dist_add_one ..).trans ?_
  rw [size_tag d.jig.climate, abs_of_pos d.jig.u_pos]
  exact d.bin_score

lemma spark_tail (P : Packet p.N c.d) : Tail (d.spark P) (c.M^100) := by
  have h : Tail d.base (c.M^10) := by
    rw [base, ← C.tag_refl]
    refine d.jig.tail_tag_of_bulk _ d.tape_bulk ?_
    rw [abs_neg, abs_of_pos d.jig.u_pos]
    tropical [d.jig.u_pos]
  refine (h.add (tail_tag d.jig.climate (d.binPort P) p.u)).mono ?_
  rw [abs_of_pos d.jig.u_pos]
  tropical [d.bin_score,d.jig.err_one,d.jig.error_pos,d.jig.big.start,d.jig.u_pos,
    bulk_nonneg d.bucket]

def tri (b : Band) : Tri f f.positive.flip b S d.tape where
  fire i := d.spark (w.packet _ _ i)
  q i := d.q (w.packet _ _ i)
  t := 0

lemma paid (hb : FitsBand c.T b) {R} (hr : Radius c R) :
    ∃ u, (d.tri b).Paid R (c.M^300) (F := F) u :=
  d.jig.paid hb hr _ d.circuit
    (fun _ ↦ (d.spark_tail _).mono (by tropical [d.jig.big.start]))
    (by
      change Tail 0 _
      rw [← d.jig.climate.embed_zero d.tape]
      apply (tail_embed d.jig.climate _).mono
      rw [d.jig.climate.embed_zero, dist_self, mul_zero]
      tropical [d.jig.big.start])


abbrev slot (_ : Bow F C w y V) (b : Band) := F.slot (f.X f.positive.flip b)

def plain (b : Band) : (d.slot b).Flag d.tape :=
  (d.tri b).pad d.jig.toSetup 0 + (d.slot b).play d.cool + (d.slot b).play d.warm

lemma plain_bias (b : Band) :
    dist (d.plain b) ((d.slot b).play d.aim) ≤ 2 * (c.M^16*p.error) := by
  have h := (d.tri b).close d.jig.toSetup d.base (d.tri b).q (c.M^16*p.error)
    (fun _ ↦ d.spark_bias _) (fun _ ↦ by rw [dist_self]; tropical [d.jig.big.start,d.jig.error_pos])
  have hh := finish_close d.jig.slot _ (finish_close d.jig.slot _ h d.cool) d.warm
  simp only [tri,add_zero,d.final_eq,Pixel.paint_const _ d.jig.slot] at hh
  exact hh

end Bow

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
