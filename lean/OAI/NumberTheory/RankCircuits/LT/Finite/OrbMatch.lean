module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Orb
public import OAI.NumberTheory.RankCircuits.LT.Finite.Kerf
public import OAI.NumberTheory.RankCircuits.LT.Finite.Slot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Flight
open GL2 Amp

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) {p : Nat.Primes} (good : Good L p)
    {v : Spot K (some p)} {w : Spot L (some p)}
    (h : w.under t.i = v) (hs : ¬ t.Split v)

private lemma gl_fix (x : GL2 w.F) :
    GL2.map (t.localJob h hs) x = x ↔ ∃ y, Spot.mapG t.i h y = x := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := (t.localJob_fixed h hs _).mp (congrArg a hx)
    obtain ⟨b,hb⟩ := (t.localJob_fixed h hs _).mp (congrArg b hx)
    obtain ⟨c,hc⟩ := (t.localJob_fixed h hs _).mp (congrArg c hx)
    obtain ⟨d,hd⟩ := (t.localJob_fixed h hs _).mp (congrArg GL2.d hx)
    refine ⟨⟨a,b,c,d,?_⟩, GL2.ext ha hb hc hd⟩
    rw [isUnit_iff_ne_zero, ← map_ne_zero (Spot.map t.i h),
      map_sub, map_mul, map_mul, ha, hb, hc, hd]
    exact x.unit.ne_zero
  · rintro ⟨x,rfl⟩
    ext <;> exact t.localJob_i ..

include good

lemma orb :
    (Amp.sub w.ballG).push (stamp (t.localJob h hs) t.d) =
      (Amp.sub v.ballG).push (fun x => traceDet (Spot.mapG t.i h x)) := by
  rw [← push_push _ (Spot.continuous_mapG ..) continuous_traceDet]
  refine w.orb _ (fun _ => Spot.map_norm ..) (t.norm_d_of_good good w)
    t.prime.pos (t.localJob_d h hs) (t.localJob_separates good h hs)
    (fun x => ?_) ((avg_sub v.ballG_compact).push (Spot.continuous_mapG ..))
  rw [t.gl_fix h hs, Subgroup.mem_map]
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨(Spot.mapG_ballG t.i h).mpr hy,y,rfl⟩,
    by rintro ⟨hy,y,rfl⟩; exact ⟨y,(Spot.mapG_ballG t.i h).mp hy,rfl⟩⟩

include h hs in
theorem eK_inert : t.Matches w.eK v.eK :=
  t.matches_nonsplit h hs (t.orb good h hs)

end Flight

end OAI.NumberTheory.RankCircuits.LT
