module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Peak
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Peak.Valid.Volta
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Rail.Layer
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Join

/-!
# High pulse assembly

Sum the bit outputs (packed by home), and peel to the clean field
layer. Obtain a segment at the base digit; then shift to all higher
digits. Proves the high-segment API.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField MT Chain
open Real hiding Angle

variable {K : GField} {p : Nat.Primes}

lemma insert_shift (j n : ℕ) (x : 𝓞 K) :
    insertWord K p j (j+n) (red K p n x) = red K p (j+n) ((p : 𝓞 K)^j * x) :=
  (red_shift_eq rfl).mpr (red_rep _)

def insertAdd (K p j n) : Word K p n →+ Word K p (j+n) where
  toFun := insertWord K p j (j+n)
  map_zero' := by simpa using insert_shift (K := K) (p := p) j n 0
  map_add' x y := by
    obtain ⟨a,rfl⟩ := red_surj _ _ _ x
    obtain ⟨b,rfl⟩ := red_surj _ _ _ y
    rw [← map_add, insert_shift, insert_shift, insert_shift, mul_add, map_add]

def upDigits (K p j n) : (Ω → Word K p n) →+ (Ω → Word K p (j+n)) where
  toFun f x := insertAdd K p j n (f x)
  map_zero' := funext (fun _ => map_zero _)
  map_add' _ _ := funext (fun _ => map_add ..)

lemma up_digits (j n : ℕ) (x : Ω → 𝓞 K) :
    digits p (j+n) ((p : Ω → 𝓞 K)^j * x) = upDigits K p j n (digits p n x) :=
  funext (fun ω => (insert_shift j n (x ω)).symm)

namespace Peak

variable {W : Web} [FineWeb W] {P : Peak W}
    {R : Rail P.X} {a b y g : R.Row Q} {s t : Set ℕ}

lemma peel (h : P.Valid) (hm : R.m = 1) (hin : R.Input W s a b)
    {d w} (bun : Valid.Bundle P R t d y g w)
    (dig : ∀ j, digits W.p 1 (g j) = digits W.p 1 (a j * b j))
    {M} (pool : d.pool M) :
    Warm M P.H (digits W.p (P.base+1) ((∑ j, y j) -
      (W.p : Letter)^P.base * R.clean W 1 a b)) := by
  rw [map_sub, map_sum, up_digits, Rail.dig_clean, map_sum, ← Finset.sum_sub_distrib]
  apply Warm.sum
  intro j _
  have pkt := hin.packet 1
  let shift := upDigits Q W.p P.base 1
  have ey : Flame M (R.C j) P.H
      (digits W.p (P.base+1) (y j) - shift (digits W.p 1 (a j * b j))) := by
    rw [← dig]
    unfold shift
    rw [← up_digits, ← map_sub]
    exact (bun.peel pool j).map (redAdd ..)

  have el : Flame M (R.C j) P.H
      (digits W.p 1 (a j * b j) - R.line W 1 a b j R.m) := by
    rw [map_mul, ← Rail.line_zero (b := b) j]
    rw [Rail.C, ← Template.strip_last (m := R.m)]
    have er := (hin.path (M := M) 1 j h.hH).err (j := 0) R.pos
    rwa [← show R.m = 0+1 from hm] at er
  have f := ey.through (by
    show Flame _ _ _ (_ - shift (R.line W 1 a b j R.m))
    rw [← map_sub]; exact el.map (insertAdd ..))
  apply Flame.warm (f.fill (R.sep_out.region j).meas h.hH _)
  exact (Combines.typeOn M (R.sep_out.region j)).map
    ((Combines.typeOn M (R.sep_out.region j)).pair (bun.packet.typed _ M j) (pkt.typed _ M j))
    (fun v => red Q W.p (P.base+1) v.1 - insertAdd _ _ _ _ v.2)

lemma layer_polar (h : P.Valid) (hl : R.Layer W s a b) :
    Burst.Polar (W := W) ⟨0,R.clean W 1 a b⟩ s P.H 0 1 (layerLoss P.X W Q P.H) := by
  let x := (⟨0,R.clean W 1 a b⟩ : Burst W Q)
  have hx : x.Good s := ⟨Deal.Good.zero,hl.toInput.uses _⟩
  have earn : credit P.X W Q P.H 0 ≤ price W.δ (x.req P.H 1) :=
    (hl.base h.temp).trans (PriceAPI.mono W.nonneg (hx.req _ _)
      (fun _ hp => R.warm_dig_clean.mp hp.2))
  refine ⟨Nat.zero_le _,hx,Burst.clear_none,?_⟩
  change _ ≤ price W.δ (x.req P.H 1) - 0
  rw [bill_zero,sub_zero,sub_zero]
  apply le_trans _ earn
  rw [bill,layerLoss,credit,sub_zero]
  push_cast
  exact le_of_eq (by ring)

variable [PackingAPI]

lemma build (h : P.Valid) :
    P.toFarm.Plan P.base (P.base+1) (P.base*W.L + 6*P.w + P.u) P.loss := by
  intro t ht
  have ht' : Space ∅ t := ⟨Set.empty_subset _, by simpa⟩
  obtain ⟨s,hs,hst⟩ := ht'.half
  let R : Rail P.X :=
    ⟨Classical.choice (PackingAPI.pack h.large), 1, h.large, le_rfl,
      by simpa using (Large.one h.large)⟩
  obtain ⟨a,b,hl,wa,-⟩ := R.layer h.source (by simpa using hs.inf) h.reps
  obtain ⟨d,y,g,hd,bun,dig⟩ := h.packet rfl hst hl.toInput wa
  let x : Burst W Q := Burst.shift ⟨0,R.clean W 1 a b⟩ P.base
  let z : Burst W Q := ⟨d,∑ j, y j⟩
  have peel : x.Peel z s t P.H (P.base+1) (P.bits * P.bitFee) := by
    refine ⟨⟨d,(zero_add d).symm,hd⟩,bun.packet.uses_sum,?_⟩
    intro M hp
    rw [Burst.dig,Burst.dig,← map_sub]
    exact Peak.peel h rfl hl.toInput bun dig hp
  exact ⟨z,peel.polar ((layer_polar h hl).shift _),
    Fits.sum (fun j _ => bun.fits j) (by simpa using h.home_count R),
    fun _ _ hp => ear_sum (I := Finset.univ) (fun j _ => bun.hit hp j)⟩

public theorem proof : API := by
  intro W _ P h j hj
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [add_assoc]
  refine ((build h).shift n (fun i => h.ready.ramp_mul ..)).weaken ?_ le_rfl
  rw [Nat.cast_add, add_mul]
  exact le_of_eq (by ring)

end Peak
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
