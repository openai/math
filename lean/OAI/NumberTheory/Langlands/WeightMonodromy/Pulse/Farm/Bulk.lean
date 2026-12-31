module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Farm
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Wick
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Drum
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Join

/-!
# Bulk segments

Both recursive and leaf bulk use stride interleaving and the
same clean scanner (`Rail.scan`); the remaining work is casting.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField MT Chain
open Real hiding Angle

namespace Farm

variable {W : Web} {K : GField} {P : Farm W K} {T : Rail P.X}
  {I : Band K.G} {w f : ℝ} {s t : Set ℕ}

variable [FineWeb W]

/-- Post-cast: peel the step in a row of the interleaving,
matching its shift. -/
lemma finish (h : P.Open) {j m base n : ℕ} (hj : j ≤ m)
    {D : Set ℕ} {r loss e : ℝ} {y : Burst W K} {g z : Ω → 𝓞 K}
    (iy : y.Inter s P.H n D base (r - loss))
    (oy : y.out = (W.p : Ω → 𝓞 K)^(base+j) * g)
    {d : Deal W} (hd : d.Step s t e)
    (uz : Uses t z) (wz : Fits z w)
    (hit : ∀ i M, y.deal.ask i M → d.ask i M → M.Ear (P.target i) z)
    (peel : ∀ M, d.pool M →
      Warm M P.H (digits W.p n (z - (W.p : Ω → 𝓞 K)^base * g))) :
    ∃ x : Burst W K, x.Inter t P.H n D base (r - (loss+e)) ∧
      Fits x.out (m * W.L + w) ∧ x.Hits P.target := by
  let x : Burst W K := ⟨y.deal+d,(W.p : Ω → 𝓞 K)^j * z⟩
  have p : y.Peel x s t P.H n e := by
    refine ⟨⟨d,rfl,hd⟩,uses_shift uz _,?_⟩
    rintro M ⟨-,pool⟩
    change Warm _ _ (digits W.p n ((W.p : Ω → 𝓞 K)^j * z) - digits W.p n y.out)
    rw [oy, add_comm base, pow_add, mul_assoc, ← map_sub, ← mul_sub, map_mul, map_pow,
      map_natCast]
    exact (peel M pool).map ((W.p : Word K W.p n)^j * ·)
  refine ⟨x,?_,fits_shift wz hj,?_⟩
  · rw [← sub_sub]
    exact p.inter iy
  · rintro i M ⟨hy,hc⟩
    exact h.ready.shift (hit i M hy hc) _

variable [PackingAPI]

public lemma cascade (h : P.Open) : P.Cascade := by
  intro m w I v l r e loss hc hk src rep tail hw he
  let T := hc.rail h
  have hn : (m+1)*l = 0 + (m+1)*l := (zero_add _).symm
  rw [← Nat.cast_add_one]
  apply Segment.bulk hn (h.stride T)
  intro j hj t ht
  have hj' : j ≤ m := Nat.lt_succ_iff.mp hj
  obtain ⟨s,hs,hst⟩ := leave_space ht
  obtain ⟨u,hu,hus⟩ := leave_space hs
  obtain ⟨x,hx,wx,hit⟩ := src u hu
  obtain ⟨a,b,y,hin,wa,wb,iy,oy,ask⟩ :=
    T.scan h.source h.temp (h.fuels m) hx hus rep tail hw (h.cnt T) wx he 0 hj' hn
  obtain ⟨d,z,hd,uz,wz,hz⟩ := hc.cast h hst hin wa wb
  refine finish h hj' iy oy hd uz wz ?_ ?_
  · intro i M hy hd
    apply hc.activate h (hz i M hd) hin hc.pos hk
    obtain ⟨ha,warm⟩ := ask i M hy
    have heard := ear_add (warm.ear (h.ready.ramp_bound I m (h.fuels m) i)) (hit i M ha)
    rwa [sub_add_cancel] at heard
  · intro M hp
    rw [pow_zero, one_mul]
    exact (hz _ _ (hd.good.claim M hp)).peel_exact hin _ h.nonneg

public lemma slab (h : P.Open) : P.Slab := by
  intro w I f v l hc rep hw
  let T := hc.toCrew.rail h
  -- Dummy tail; temperature at drum inputs is zero, there is no child.
  have tail : Reps K W.p 0 v := by
    let := subsingleton_word_zero K W.p
    exact ⟨0,fun _ => Subsingleton.elim ..,Fits.zero⟩
  obtain ⟨e,he⟩ : ∃ e : ℕ, w + P.u + 2 ≤ ((l+0+e:ℕ):ℝ) * W.L := by
    obtain ⟨e,he⟩ := exists_nat_gt ((w + P.u + 2)/W.L)
    exact ⟨e,(div_le_iff₀ W.L_pos).mp (he.le.trans (by exact_mod_cast Nat.le_add_left ..))⟩
  have dummy : Burst.Polar (0 : Burst W K) ∅ 0 0 l 0 := by
    simpa [bill,chi] using
      Burst.Polar.idle (W := W) (K := K) (s := ∅) (H := 0) (Nat.zero_le l)
  have loss : scanCost P.X W K P.H 0 l 0 e 0 = l * layerLoss P.X W K P.H := by
    simp [scanCost,bill,chi]
  rw [← Nat.cast_add_one, ← loss]
  apply Segment.bulk rfl (h.stride T)
  intro j hj t ht
  have hj' : j ≤ P.k := Nat.lt_succ_iff.mp hj
  obtain ⟨s,hs,hst⟩ := leave_space ht
  have hs' : Space ∅ s := ⟨Set.empty_subset _, by simpa⟩
  obtain ⟨a,b,y,hin,wa,wb,iy,oy,-⟩ :=
    T.scan h.source h.temp le_rfl dummy hs' rep tail hw (h.cnt T)
      Fits.zero he P.k hj' rfl
  obtain ⟨d,z,hd,uz,wz,hit,peel⟩ := hc.wick h hst hin wa wb
  refine finish h hj' iy oy hd uz wz ?_ ?_
  · intro i M _ hd
    apply hit i M hd
    rw [anchor_cold _ _ (mul_one P.k).ge]
    exact fun j => typed_zero (hin.anchor.typed i M j)
  · intro M hp
    exact (peel M hp _).through (Nat.le_add_left ..)

end Farm
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
