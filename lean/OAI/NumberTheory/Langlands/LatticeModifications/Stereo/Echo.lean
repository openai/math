module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Clip
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.SampleBase

/-!
Tests for settlement on sampling sticker votes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply PIT Anchor Almanac Emission Cuisine.Tide
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
  {U : UFrame I} {V : UFrame J}
  {A : Type} {D : UFrame A}
  {I' : A → Type} {U' : ∀ a, UFrame (I' a)}
  {J' : A → Type} {V' : ∀ a, UFrame (J' a)}
variable [Serre.Available.{0}]

section
variable {π : (D.bind U').Reindex U}
    {H : I → Heart} {X : ∀ i, (H i).C}

local notation "P" => mesa U H X
local notation "R" => island H π X

lemma settles_vote (p : (P).Domain) :
    Settles H π X ((P).vote p) (fun a => (R a).vote (fun i => p (slice π a i))) := by
  refine ⟨p,rfl,?_⟩
  simpa only [dist_self] using (tendsto_const_nhds (x := (0:ℝ)) (f := D.f))

lemma settles_dist (ok : (P).Ok)
    {x y : (P).Result} {x' y' : ∀ a, (R a).Result}
    (h : Settles H π X x x') (k : Settles H π X y y') :
    Tendsto (fun a => dist (x' a) (y' a)) D.f (𝓝 (dist x y)) := by
  obtain ⟨p,rfl,h⟩ := h
  obtain ⟨q,rfl,k⟩ := k
  let u a := (R a).vote (fun i => p (slice π a i))
  let v a := (R a).vote (fun i => q (slice π a i))
  have e : Tendsto (fun a => dist (u a) (v a)) D.f (𝓝 (dist _ _)) :=
    (rows_tendsto_iff _ ((island_ok π ok).mono fun a j =>
        (R a).resonance j _ _)).mp (((P).resonance ok p q).comp π.tendsto)
  apply e.congr_dist
  have hk := h.add k
  rw [add_zero] at hk
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hk
  exact fun _ => dist_dist_dist_le _ _ _ _

lemma settles_dense (ok : (P).Ok)
    (x : (P).Result) (x' : ∀ a, (R a).Result)
    (h : ∀ ε > 0, ∃ y y', Settles H π X y y' ∧ dist x y < ε ∧
      Tendsto (fun a => dist (x' a) (y' a)) D.f (𝓝 (dist x y))) :
    Settles H π X x x' := by
  obtain ⟨p, rfl⟩ := (P).surjective ok x
  refine ⟨p, rfl, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨y,y',s,l,t⟩ := h (ε/2) (by positivity)
  filter_upwards [t.eventually (gt_mem_nhds l),
      (settles_dist ok (settles_vote p) s).eventually (gt_mem_nhds l)] with a e d
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact lt_of_le_of_lt (dist_triangle_right _ _ (y' a)) ((add_lt_add d e).trans_le (by linarith))
end

omit [Serre.Available] in
lemma progress {K : Career s U W}
    {π : (D.bind U').Reindex U} {t : Buoy I B.N.op} {qs : A → Qty}
    (v : t.Valid K.lot)
    (row : ∀ᶠ a in D.f, (t.resize (slice π a) (qs a)).Valid (K.row π a).lot) :
    Progress D K.f t.fare qs := by
  exact ⟨v.focal.white,row.mono fun _ h => h.focal.white,
    buoyApproaches (x := K.years) (m := K.m) π v row⟩


section
variable {K : Career s U W} {L : Career s V Y} {b : U.Branch V} {k : Tracks W Y}
    {wide : Qty → Prop} {x : K.Draft} {y : L.Draft}

/-- Compare with an infimum of speaking values. -/
lemma Clip.dist (law : StepLamp s)
    (c : Clip K L b k wide x y)
    (t : Buoy I B.N.op) (r : Buoy J B.N.op) (er : t.reindex b.base = r)
    (v : t.Valid K.lot) (w : wide t.fare)
    (Ω) (d : Finset (Plaque S))
    (p : Plaque S → (K.radio t).Cut) (q : Plaque S → (L.radio r).Cut)
    (e : ∀ m ∈ d, Flows b k (p m) (q m)) :
    dist (x.k t Ω) (d.inf (fun m => (K.radio t).speak U (p m))) =
    dist (y.k r Ω) (d.inf (fun m => (L.radio r).speak V (q m))) := by
  subst r
  obtain ⟨P,h,sa⟩ := c.step
  let u : P.Band := ⟨_, fun _ => id, h.plugged.whole⟩
  have f := (Mic.push (((t.strip u).place h.plugged).total v.holds)).comp
    (Mic.sub h.plugged.flash.left_scales _)
  have g := Mic.sub (Flash.right_scales b L.lot.H) (G L.lot ((t.reindex b.base).batch L.lot))
  have w' := c.escapes t v
  rw [← f.iso.dist_eq]
  conv_rhs => rw [← g.iso.dist_eq]
  congr 1
  · exact sa u t v w w' Ω
  · erw [f.infs, g.infs]
    exact Finset.inf_congr rfl fun m hm => law.speak h c.left c.right v w' _ _ (e m hm) u
end

omit [Serre.Available] in
lemma ValidTracks.lifts {b : U.Branch V} {k : Tracks W Y} (v : ValidTracks b k)
    {r : I → Sigils} {t : J → Sigils}
    (e : ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, r i = t j)
    (p : Remote S W r) : ∃ q : Remote S Y t, Flows b k p q := by
  classical
  let y (i) : ∀ j, B.Cuts S (Y j) (r i) :=
    if h : ∃ x, (k i).rel (p i) x then h.choose else ⊥
  refine ⟨fun j => if h : r (b.base j) = t j then
    cast (congrArg (B.Cuts S (Y j)) h) (y (b.base j) j) else ⊥, ?_⟩
  filter_upwards [v,e] with i hv hi
  refine ⟨y i, ?_, ?_⟩
  · rw [show y i = _ from dite_eq_left (hv.lifts (p i))]
    exact (hv.lifts (p i)).choose_spec
  filter_upwards [hi, b.back i] with j hj hb
  subst i
  rw [dite_eq_left hj]
  exact (cast_heq _ _).symm

lemma Clip.lifts {K : Career s U W} {L : Career s V Y} {b k wide x y}
    (c : Clip K L b k wide x y) {t : Buoy I B.N.op}
    (p : (K.radio t).Cut) :
    ∃ q : (L.radio (t.reindex b.base)).Cut, Flows b k p q := by
  obtain ⟨P,h,-⟩ := c.step
  refine h.valid.lifts ?_ p
  exact (h.note 0 0 t.toSticker).mono fun _ a => a.mono fun _ e => congrArg Shipment.w e

omit [Serre.Available] in
lemma Flows.ricochet {b : U.Branch V} {k : Tracks W Y}
    {r : I → Sigils} {t : J → Sigils}
    {p : Remote S W r} {q : Remote S Y t}
    (h : Flows b k p q)
    (π : (D.bind U').Reindex U) (ρ : (D.bind V').Reindex V) :
    ∀ᶠ a in D.f, ∀ {b' : (U' a).Branch (V' a)} {k'},
      Ricochet b k (slice π a) (slice ρ a) b' k' →
      Flows b' k' (fun i => p (slice π a i)) (fun j => q (slice ρ a j)) := by
  filter_upwards [slice_eventually π h] with a ha b' k' e
  filter_upwards [ha,e.rel] with i hi hr
  obtain ⟨y,hy,eq⟩ := hi
  exact ⟨_,hr hy,(e.bridges.traces i).eventually eq⟩

omit [Serre.Available] in
lemma resize_comm {i j : Type} {u : UFrame i} {v : UFrame j}
    {l : i → I} {r : j → J} {b : U.Branch V} {b' : u.Branch v}
    (e : b.Bridges b' l r) (t : Buoy I B.N.op) (q) :
    (t.resize l q).reindex b'.base = (t.reindex b.base).resize r q :=
  congrArg (t.resize · q) (funext fun j => (e.base j).symm)


abbrev Radio.note (z : Radio s W) (U : UFrame I) (p : Plaque S → z.Cut)
    (d : Finset (Plaque S)) :=
  d.inf (fun m => z.speak U (p m))

abbrev Radio.cutRow (z : Radio s W) (π : (D.bind U').Reindex U)
    (p : Plaque S → z.Cut) (a : A) :=
  fun m i => p m (slice π a i)

abbrev Radio.noteRow (z : Radio s W) (π : (D.bind U').Reindex U)
    (p : Plaque S → z.Cut)
    (d : Finset (Plaque S)) (a) :=
  Radio.note (fun i => z (slice π a i)) (U' a) (z.cutRow π p a) d

lemma Radio.note_settles (z : Radio s W) (π : (D.bind U').Reindex U)
    (ok : (z.table U).Ok)
    (p : Plaque S → z.Cut) (d : Finset (Plaque S)) :
    Settles (z.table U).H π (z.table U).X (z.note U p d) (z.noteRow π p d) :=
  Settles.infs (fun m _ => settles_vote (z.play (p m))) ok

omit [Serre.Available] in
private theorem tendsto_eq {I : Type} {u : Filter I} {f : I → ℝ}
    {a b : ℝ} (e : a = b) : Tendsto f u (𝓝 b) → Tendsto f u (𝓝 a) :=
  e ▸ id

theorem slideBack (law : StepLamp s)
    {I J A : Type} {D : UFrame A} {U : UFrame I} {V : UFrame J}
    {I' : A → Type} {U' : ∀ a, UFrame (I' a)} {J' : A → Type} {V' : ∀ a, UFrame (J' a)}
    {W : I → WireSys B.N} {Y : J → WireSys B.N}
    {K : Career s U W} {L : Career s V Y} {b k x y wide}
    (π : (D.bind U').Reindex U) (ρ : (D.bind V').Reindex V)
    (wider : Qty → (A → Qty) → Prop)
    (wide' : A → Qty → Prop)
    {x' : ∀ a, (K.row π a).Draft} {y' : ∀ a, (L.row ρ a).Draft} :
    Clip K L b k wide x y → K.Audible wide x →
    (∀ q qs, wider q qs → Progress D K.f q qs →
      wide q ∧ ∀ᶠ a in D.f, wide' a (qs a)) →
    (∀ᶠ a in D.f, ∃ b' k',
      Clip (K.row π a) (L.row ρ a) b' k' (wide' a) (x' a) (y' a) ∧
      Ricochet b k (slice π a) (slice ρ a) b' k') →
    L.Resampled ρ wider y y' → K.Resampled π wider x x' := by
  intro c heard fees rows after t qs w v vl Ω
  obtain ⟨w₀,we⟩ := fees _ _ w (progress v vl)
  obtain ⟨p,hp⟩ := heard t w₀ v
  let r := t.reindex b.base
  let t' a := t.resize (slice π a) (qs a)
  let r' a := r.resize (slice ρ a) (qs a)
  choose q hq using fun m => c.lifts (p m)
  have vr := c.escapes t v
  have vr' : ∀ᶠ a in D.f, (r' a).Valid (L.row ρ a).lot := by
    filter_upwards [rows,vl] with a ca va
    obtain ⟨b',k',c',e⟩ := ca
    dsimp only [r', r]
    exact (resize_comm e.bridges t (qs a)) ▸ c'.escapes (t' a) va
  have rhs := after r w vr vr' Ω
  refine settles_dense v.holds _ _ fun ε hε => ?_
  obtain ⟨cell,hcell⟩ := (Metric.tendsto_nhds.mp (hp Ω) ε hε).exists
  let d := cell.parts
  refine ⟨_,_, (K.radio t).note_settles π v.holds p d, (dist_comm ..).trans_lt hcell, ?_⟩
  refine tendsto_eq (Clip.dist law c t r rfl v w₀ Ω d p q (fun m _ => hq m)) ?_
  apply (settles_dist vr.holds rhs
    ((L.radio r).note_settles ρ vr.holds q d)).congr'
  have all := (eventually_all_finset d).mpr fun m _ => (hq m).ricochet π ρ
  filter_upwards [rows,we,vl,all] with a ca wd vt fl
  obtain ⟨b',k',c',e⟩ := ca
  symm
  exact Clip.dist law c' (t' a) (r' a) (resize_comm e.bridges ..) vt wd Ω d
    ((K.radio t).cutRow π p a) ((L.radio r).cutRow ρ q a) (fun m h => fl m h e)

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
