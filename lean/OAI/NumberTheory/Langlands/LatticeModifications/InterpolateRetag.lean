module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MoveTo
public import OAI.NumberTheory.Langlands.LatticeModifications.Associate
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth

/-!
# Changing tags in strings (through positive depth)

Lang contraction transports framed strings when we change tags with
positive-depth contact. The correction is canonical on frames; we do not
need uniqueness on strings. For paired strings we freeze the exchanged legs,
thus moving both strings together.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Tags

open Gauge Profile

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {D D' : Tags P A R}

namespace Framed

/-- Congruence on framed strings. -/
structure Alike (I : Ideal R) (x : D.Framed) (y : D'.Framed) : Prop where
  close : Congr I y.close x.close
  lat (j : P.Vertex) : Congr I (y.latFrame j) (x.latFrame j)
  aux (i : P.Aux) : Congr I (y.auxFrame i) (x.auxFrame i)

lemma Alike.symm {I : Ideal R} {x : D.Framed} {y : D'.Framed}
    (h : Alike I x y) : Alike I y x :=
  ⟨h.close.symm, fun i => (h.lat i).symm, fun i => (h.aux i).symm⟩

lemma Alike.trans {D'' : Tags P A R} {I : Ideal R}
    {x : D.Framed} {y : D'.Framed} {z : D''.Framed}
    (h : Alike I x y) (h' : Alike I y z) : Alike I x z :=
  ⟨h'.close.trans h.close, fun i => (h'.lat i).trans (h.lat i),
    fun i => (h'.aux i).trans (h.aux i)⟩

/-- Transport statement on framed strings. -/
structure Ride (I : Ideal R) (x : D.Framed) (y : D'.Framed) : Prop extends Alike I x y where
  data : y.data = x.data

lemma Ride.self {I : ℝ → Ideal R} {p s : ℝ}
    {x y : D.Framed} (h : Ride (I s) x y)
    (ok : D.DepthOK I p) (hs : 0 < s) : y = x :=
  Near.eq ok ⟨s, hs, h.close⟩ h.data

theorem retag {I : ℝ → Ideal R} {p s : ℝ}
    (x : D.Framed) (ok : D.DepthOK I p) (hs : 0 < s) (hF : D.F = D'.F)
    (ht : ∀ i, (D'.z i).val - (D.z i).val ∈ I s) :
    ∃ y : D'.Framed, Ride (I s) x y := by
  let b := VertexData.map (algebraMap A R) x.data
  let f := Ideal.Quotient.mk (I s)
  have hz : (fun i => Units.map f.toMonoidHom (D'.z i)) =
      fun i => Units.map f.toMonoidHom (D.z i) :=
    funext fun i => Units.ext (Ideal.Quotient.eq.mpr (ht i))
  have trip : Congr (I s) (D'.trip x.data) (D.trip x.data) := by
    change map f (b.trip D'.z) = map f (b.trip D.z)
    rw [VertexData.map_trip, VertexData.map_trip, hz]
  have near : Congr (I s) x.close (D.F x.close * D'.trip x.data) := by
    simpa only [← x.lang] using (Congr.refl (I s) (D.F x.close)).mul trip.symm
  obtain ⟨c, hc, hl⟩ := (ok.solve hs _ _ near).exists
  refine ⟨⟨x.data, c, by rw [← hF]; exact hl.symm⟩, ⟨hc, ?_, ?_⟩, rfl⟩
  · intro j
    change Congr (I s) (D'.F c * b.travel D'.z j) (D.F x.close * b.travel D.z j)
    rw [← hF]
    apply Congr.mul
    · exact (ok.F_congr hs hc).mono (ok.anti <| le_mul_of_one_le_left hs.le ok.one_lt.le)
    · change map f _ = map f _
      rw [VertexData.map_travel, VertexData.map_travel, hz]
  · intro i
    change map f (b.move D'.z (.inr i)) = map f (b.move D.z (.inr i))
    rw [VertexData.map_move, VertexData.map_move, hz]

/-- Left gauge between two framed strings (even at different tags). -/
def slideGauge (x : D.Framed) (y : D'.Framed) (i : P.Vertex) : Gauge n E R :=
  y.latFrame i * (x.latFrame i)⁻¹

lemma slideGauge_smul (x : D.Framed) (y : D'.Framed) (i : P.Vertex) :
    x.slideGauge y i • x.string.lat i = y.string.lat i := by
  rw [slideGauge, string_lat, Coset.smul_mk, inv_mul_cancel_right]
  rfl

lemma slideGauge_refl (x : D.Framed) (i : P.Vertex) :
    x.slideGauge x i = 1 :=
  mul_inv_cancel _

lemma slideGauge_succ {x : D.Framed} {y : D'.Framed} (h : y.data = x.data)
    (i : P.Leg) (hz : D'.z (.inl i) = D.z (.inl i)) :
    x.slideGauge y i.succ = x.slideGauge y i.castSucc := by
  rw [slideGauge, latFrame_succ, latFrame_succ, h, hz]
  simp [slideGauge, mul_assoc]

lemma Alike.slideGauge_congr {x : D.Framed} {y : D'.Framed} {I : Ideal R}
    (h : Alike I x y) (i : P.Vertex) : Congr I (x.slideGauge y i) 1 := by
  rw [← slideGauge_refl x i]
  exact (h.lat i).mul (.refl ..)

end Framed
end Tags

namespace FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

/-- Quake at fixed shape and scope. -/
abbrev QuakeShape.play (a : S.QuakeShape) (l : S.Scope p)
    (t : S.clock.Panel → StringTag p) : l.Quake := ⟨a, t⟩

namespace Scope.Quake

variable {t t' : S.clock.Panel → StringTag p}

local notation "Fr(" u ")" => Tags.Framed (tags (QuakeShape.play a l u) false)

/-- A slide on paired strings, with chosen frames for its left inputs. -/
structure Shift (x : Fr(t)) (y : Fr(t')) (L : (a.play l t).Pair)
    (M : (a.play l t').Pair) : Prop where
  left : x.string = L.string false
  left' : y.string = M.string false
  label : M.label = L.label
  right (j : (a.profile true).Vertex) :
    (M.string true).lat j = x.slideGauge y (a.toLeft j) • (L.string true).lat j

lemma retagShift {x : Fr(t)} {L : (a.play l t).Pair}
    (hx : x.string = L.string false) {s : Set S.Leg} (h : a.Concord s)
    (fixed : ∀ i ∈ s, t' (.inl i) = t (.inl i))
    (y : Fr(t')) (hy : s.Nonempty → y.data = x.data) :
    ∃ M : (a.play l t').Pair, Shift x y L M := by
  obtain ⟨M, hl, hy', hr⟩ := slide L h t' fixed y.string (x.slideGauge y)
    (fun _ => by rw [← hx, Tags.Framed.slideGauge_smul])
    (fun i hi => Tags.Framed.slideGauge_succ (hy ⟨_, hi⟩) i
      (congrArg Tag.z (fixed ((a.arr _).legEquiv i) hi)))
  exact ⟨M, hx, hy'.symm, hl, hr⟩

lemma Shift.self {x : Fr(t)} {L M : (a.play l t).Pair}
    (h : Shift x x L M) : M = L := by
  refine Pair.ext (funext ?_) h.label
  rintro (_|_)
  · exact h.left'.symm.trans h.left
  · refine Tags.String.ext (funext fun j => ?_) (funext fun i => ?_)
    · rw [h.right, Tags.Framed.slideGauge_refl, one_smul]
    · erw [← L.compat.1, ← M.compat.1, h.left'.symm.trans h.left]

local notation "K" => Tilt p (Cp p)
local notation "R" => Witt.Frame p K

/-- Contact on the two strings; no condition on the tags. -/
structure Touch (I : Ideal R) (L : (a.play l t).Pair) (M : (a.play l t').Pair) : Prop where
  label : L.label = M.label
  lat (b : Bool) (j : (a.profile b).Vertex) :
    Coset.Close I ((L.string b).lat j) ((M.string b).lat j)
  aux (b : Bool) (i : (a.profile b).Aux) :
    Coset.Close I ((L.string b).aux i) ((M.string b).aux i)

namespace Touch

variable {L : (a.play l t).Pair} {M : (a.play l t').Pair}
  {I J : Ideal (Witt.Frame p (Tilt p (Cp p)))}

lemma refl (I : Ideal R) (L : (a.play l t).Pair) : Touch I L L :=
  ⟨rfl, fun _ _ => .refl .., fun _ _ => .refl ..⟩

lemma symm (h : Touch I L M) : Touch I M L :=
  ⟨h.label.symm, fun _ _ => (h.lat ..).symm, fun _ _ => (h.aux ..).symm⟩

lemma trans {t''} {N : (a.play l t'').Pair} (h : Touch I L M) (h' : Touch I M N) :
    Touch I L N :=
  ⟨h.label.trans h'.label,
    fun _ _ => (h.lat ..).trans (h'.lat ..), fun _ _ => (h.aux ..).trans (h'.aux ..)⟩

lemma mono (h : Touch I L M) (le : I ≤ J) : Touch J L M :=
  ⟨h.label, fun _ _ => (h.lat ..).mono le, fun _ _ => (h.aux ..).mono le⟩

end Touch

lemma Shift.touch {x : Fr(t)} {y : Fr(t')} {L : (a.play l t).Pair} {M : (a.play l t').Pair}
    (h : Shift x y L M) {I : Ideal R}
    (ride : Tags.Framed.Alike I x y) : Touch I L M := by
  have ha : ∀ i, Coset.Close I ((M.string false).aux i) ((L.string false).aux i) := by
    intro i
    rw [← h.left, ← h.left']
    exact Coset.close_mk_of_congr (ride.aux i)
  refine Touch.symm ⟨h.label, ?_, ?_⟩
  · rintro (_|_) j
    · rw [← h.left, ← h.left']
      exact Coset.close_mk_of_congr (ride.lat j)
    · rw [h.right]
      simpa only [one_smul] using
        (Coset.Close.refl I ((L.string true).lat j)).smul
          (ride.slideGauge_congr (a.toLeft j))
  · rintro (_|_) i
    · exact ha i
    · erw [← L.compat.1, ← M.compat.1]
      exact ha i

theorem touch_bot_of_assoc (h : ∀ i, Associated (t i).α (t' i).α)
    (L : (a.play l t).Pair) : ∃ M : (a.play l t').Pair, Touch ⊥ L M := by
  choose u hu using h
  let f (b : Bool) : Tags.Associate ((a.play l t).tags b) ((a.play l t').tags b) :=
    ⟨fun i => u ((a.arr b).panelEquiv i), fun _ => (hu _).symm, rfl⟩
  exact ⟨⟨fun b => (f b).onString (L.string b), L.label, L.compat⟩,
    rfl, fun _ _ => .refl .., fun _ _ => .refl ..⟩

lemma framed_ok (q : l.Quake) (b : Bool) :
    (q.tags b).DepthOK (Tags.depth p K) (p : ℝ) :=
  Tags.witt_depthOK ..

local notation "A" => AinfC p

lemma lift_framed {d : ℝ} (hd : 0 < d)
    (h : ∀ i, (t i).α - (t' i).α ∈ Tags.integralDepth p K d)
    (x : Fr(t)) : ∃ y : Fr(t'), Tags.Framed.Ride (Tags.depth p K d) x y := by
  refine Tags.Framed.retag (D' := (a.play l t').tags false) x
    ((a.play l t).framed_ok false) hd rfl ?_
  intro i
  let j := (a.arr false).panelEquiv i
  change algebraMap A R (t' j).α - algebraMap A R (t j).α ∈ _
  rw [← map_sub, ← Ideal.mem_comap, Tags.comap_depth]
  simpa using neg_mem (h j)

theorem touch_of_contact {d : ℝ} (hd : 0 < d)
    {s : Set S.Leg} (h : a.Concord s)
    (fixed : ∀ i ∈ s, Associated (t (.inl i)).α (t' (.inl i)).α)
    (contact : ∀ i, ∃ u : Aˣ, (t i).α - u.val * (t' i).α ∈ Tags.integralDepth p K d)
    (L : (a.play l t).Pair) :
    ∃ M : (a.play l t').Pair, Touch (Tags.depth p K d) L M := by
  have mk (i) : ∃ r : StringTag p,
      (t i).α - r.α ∈ Tags.integralDepth p K d ∧ Associated r.α (t' i).α ∧
      (Associated (t i).α (t' i).α → r = t i) := by
    by_cases e : Associated (t i).α (t' i).α
    · exact ⟨_, by simp, e, fun _ => rfl⟩
    obtain ⟨u, hu⟩ := contact i
    refine ⟨⟨u.val * (t' i).α, ?_⟩, hu, Associated.symm ⟨u, mul_comm ..⟩, fun he => (e he).elim⟩
    obtain ⟨c, hc, hc'⟩ := (t i).deep
    have anti : Antitone (Tags.integralDepth p K) := by
      intro _ _ le
      rw [← Tags.comap_depth, ← Tags.comap_depth]
      exact Ideal.comap_mono (Tags.completeDepth_depth.anti le)
    refine ⟨min c d, lt_min hc hd, ?_⟩
    simpa using sub_mem (anti (min_le_left c d) hc') (anti (min_le_right c d) hu)

  choose r hr hr' hr'' using mk
  obtain ⟨x, hx⟩ := Tags.Framed.string_surjective (L.string false)
  obtain ⟨y, ride⟩ := lift_framed hd hr x
  obtain ⟨N, hN⟩ := retagShift hx h (fun i hi => hr'' _ (fixed i hi)) y (fun _ => ride.data)
  obtain ⟨M, hM⟩ := touch_bot_of_assoc hr' N
  exact ⟨M, (hN.touch ride.toAlike).trans (hM.mono bot_le)⟩

end Scope.Quake
end FieldSetup
end OAI.NumberTheory.Langlands.LatticeModifications
