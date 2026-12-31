module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cased
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor

/-!
# Mooring a point

At any fixed positive contact depth, on an ordinary single slot,
the poses allowed for a point lie in a fixed moored tier.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter

namespace Tags.String

variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
  {n : ℕ} {E : Type} [Finite E] {P : Profile n E}
  {D D' : Tags P (WittVector p (unitBall K)) (Witt.Frame p K)}

private lemma anchored (x : D.String) (s : ℝ) [TopologicalSpace.SeparableSpace K] :
    ∃ t, x.Anchored s t := by
  have h (i) : ∀ᶠ t in atTop, (x.lat i).Anchored s t := by
    obtain ⟨t,h⟩ := (x.lat i).exists_anchored s
    exact (eventually_ge_atTop t).mono fun _ ht => h.mono le_rfl ht
  have g (i) : ∀ᶠ t in atTop, (x.aux i).Anchored s t := by
    obtain ⟨t,h⟩ := (x.aux i).exists_anchored s
    exact (eventually_ge_atTop t).mono fun _ ht => h.mono le_rfl ht
  exact ((eventually_all.mpr h).and (eventually_all.mpr g)).exists

private lemma carries {x : D.String} {y : D'.String} {s t}
    (h : x.Anchored s t) (e : Synch s x y) : y.Anchored s t := by
  constructor
  · intro i
    obtain ⟨a,ha,h⟩ := h.1 i
    exact ⟨a,ha,(e.lat i).symm.trans h⟩
  · intro i
    obtain ⟨a,ha,h⟩ := h.2 i
    exact ⟨a,ha,(e.aux i).symm.trans h⟩

end Tags.String

open Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

private lemma carry_right {q : l.Quake} (ord : q.shape.Ordinary) {s t}
    (x : q.Pair) (h : (x.string false).Anchored s t) :
    x.Anchored s t := by
  rintro (_|_)
  · exact h
  constructor
  · intro j
    have len : (q.profile false).word.length = (q.profile true).word.length :=
      congrArg (fun a : Arrangement S.n S.Emb S.Leg => a.profile.word.length)
        (q.shape.arr_eq ord)
    have n := congrArg (· + 1) len
    let i : (q.profile false).Vertex := ⟨j.val, j.isLt.trans_eq n.symm⟩
    rw [← x.compat.2 i j (by
      change ((q.shape.order false).take j.val).Perm _
      rw [ord])]
    exact h.1 i
  · intro i
    rw [← x.compat.1 i]
    exact h.2 i

variable {I : Type} {U : UFrame I} {j : ℕ}

private lemma zone_anchor {v : I → Venue l y} {f : Fleck v j} {x}
    (h : f.FirstLight U x)
    (nw : S.clock.Native p ((y j).order false) f.blot.w)
    (ord : (y j).Ordinary) {u : ℝ} (hu : 0 < u) :
    ∃ d t, 0 < d ∧ ∀ᶠ i in U.f, ∀ a ∈ f.zone i u, a.Anchored d t := by
  let speed := ((y j).arr false).boxSpeed p f.blot.w
  have : Nonempty (((y j).arr false).profile.BoxIdx) := ⟨.inl 0⟩
  obtain ⟨k,hk⟩ := Finite.exists_min speed
  have hp : 0 < speed k := (((y j).arr false).boxSpeed_fast p.2.pos nw).pos k
  obtain ⟨b,hb,he⟩ := h.near
  let d := min b (speed k * u)
  have := FieldSetup.Scope.tilt_separable p
  obtain ⟨t,ht⟩ := anchored x d
  refine ⟨d,t,lt_min hb (mul_pos hp hu),?_⟩
  filter_upwards [he] with i hi a ha
  obtain ⟨z,hz,e⟩ := hi
  rw [f.zone_of hz] at ha
  apply carry_right ord
  refine carries ht ((e.mono (min_le_left ..)).trans ?_)
  exact (Box.link ha.1).mono fun _ => (min_le_right ..).trans
    (mul_le_mul_of_nonneg_right (hk _) hu.le)

theorem Station.quay_spot
    (r : Station I l y) {f : Fleck r.v j} {A : Badges} {x}
    (h : f.FirstLight U x)
    (nw : S.clock.Native p ((y j).order false) f.blot.w)
    (ord : (y j).Ordinary) {u : ℝ} (hu : 0 < u)
    (hj : A.slots = {j}) :
    ∃ n, ∀ᶠ i in U.f, ∀ P ∈ r.spot A f i u, r.Quay A n i P := by
  obtain ⟨d,t,hd,e⟩ := zone_anchor h nw ord hu
  obtain ⟨m,b⟩ := r.allows_spot (h.cased nw) hj
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hd
  let n := max k (max m t)
  have hn : ((n : ℝ) + 1)⁻¹ ≤ d := by
    rw [← one_div]; refine le_trans ?_ hk.le; gcongr; exact le_max_left ..
  refine ⟨n,?_⟩
  filter_upwards [e,b] with i ei bi P hP
  refine ⟨(bi u hu P hP).mono (by omega), ?_⟩
  rintro ⟨a,ha⟩
  obtain rfl : a = j := by simpa [hj] using ha
  obtain ⟨ha,z⟩ := hP.1
  exact (ei _ z).mono hn (by omega)

end OAI.NumberTheory.Langlands.LatticeModifications
