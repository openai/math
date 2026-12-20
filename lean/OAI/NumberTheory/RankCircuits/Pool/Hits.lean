module
public import OAI.NumberTheory.RankCircuits.Lens.LensCross

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable (z : Station)

open Classical in
/-- All full hits, low narrow; both slots live and prime retained. -/
@[internal] def hits (L H : Slot) : HFinset hPrimes :=
  if z.Live L ∧ z.Live H then
    HitSide.lo.eligible L H ∩ z.primes else ∅

variable {L H : Slot} {p : HPrime}

theorem mem_hits :
    p ∈ z.hits L H ↔ z.Live L ∧ z.Live H ∧ HitSide.lo.Eligible L H p ∧ z.Has p := by
  unfold hits
  split
  · rw [HFinset.mem_inter, HitSide.mem_eligible]
    exact ⟨fun h => ⟨‹_ ∧ _›.1,‹_ ∧ _›.2,h⟩,fun h => h.2.2⟩
  · have no : p ∉ (∅ : HFinset hPrimes) := by standardize; simp
    exact iff_of_false no (fun h => ‹¬ (z.Live L ∧ z.Live H)› ⟨h.1,h.2.1⟩)

instance (g : Scale) [g.Light z.primes] : g.Light (z.hits L H) :=
  Scale.light_of_subset (fun _ hp => ((z.mem_hits).mp hp).2.2.2)

abbrev hitIdx (L H : Slot) := ISub (HFinset.pred (z.hits L H))

instance (g : Scale) [g.Light z.primes] : g.Small (z.hitIdx L H) := Scale.light_small ..

theorem mem_hits_ival (i : z.hitIdx L H) : ival i ∈ z.hits L H :=
  HFinset.mem_pred.mp (ival_mem i)

theorem hits_has (hp : p ∈ z.hits L H) : z.Has p :=
  (z.mem_hits.mp hp).2.2.2

theorem hits_low (hp : p ∈ z.hits L H) : z.Live L := (z.mem_hits.mp hp).1
theorem hits_high (hp : p ∈ z.hits L H) : z.Live H := (z.mem_hits.mp hp).2.1
theorem hits_eligible (hp : p ∈ z.hits L H) : HitSide.lo.Eligible L H p :=
  (z.mem_hits.mp hp).2.2.1

theorem hits_pairing (hp : p ∈ z.hits L H) :
    z.Pairing (HitSide.lo.low L H p) (HitSide.lo.high L H p) p 1 :=
  (z.hits_eligible hp).pairing (z.hits_low hp) (z.hits_high hp) (z.hits_has hp)

/-- A good pool. -/
abbrev PoolCross (L H : Slot) :=
  z.LensCross .lo L H (z.hits L H)

theorem poolCross_of (pnt : PNT.Effective)
    (l : L.Good z.u) (h : H.Good z.u) (small : HitSide.lo.error L H ≺ 1)
    (all : ∀ p, HitSide.lo.Eligible L H p → z.Has p) :
    z.PoolCross L H := by
  apply LensCross.of_good _ l h (fun _ hp => z.hits_has hp)

  rw [show z.hits L H = HitSide.lo.eligible L H from ?_]
  · exact HitSide.Stencil.of_eligible pnt small
  apply HFinset.ext; intro p
  rw [z.mem_hits, HitSide.mem_eligible]
  exact ⟨fun hp => hp.2.2.1, fun hp => ⟨z.live l.1,z.live h.1,hp,all _ hp⟩⟩

end OAI.NumberTheory.RankCircuits.Square.Station
