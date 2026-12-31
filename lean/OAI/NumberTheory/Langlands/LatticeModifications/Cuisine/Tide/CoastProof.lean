module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Moor
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Spindle
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.SampleBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Both Coast path principles and the high sample law.

For high sample crossing, reduce to matching at a buoy, as at high lens/rise.
The connecting zigzag at one pin y consists of glides and stays
at y or a single snip level. Thus given the row approaches condition
at y, it holds all along the path (row stock inflates, hence
the opening used for snip is still growing there).
Now each step moves the cuts not only at the base but also on rows.
Indeed it is still a glide of moments: the two row masses agree
because weights at y already agree eventually.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}


section Punts
open Sponge
variable {q : Qty} {a b : Batch (x.machine m).N}

private theorem of_spools (h : Primed U p s F m) {v}
    (g : Spools (m.station U F) (x.lamp m) q v a b) :
    ∃ i, Current (m.station U F) (x.lamp m) True (Swarm (m.station U F) q) a b i := by
  induction g with
  | edge f u v n firm _ =>
    have iso := (Tape.neutral_iff_meal (p := x.lamp m) h.balance
      (h.geo.cal.hasRoom u) (h.geo.cal.hasRoom v) f).mp n
    exact ⟨iso.iso,.edge u v ⟨f,rfl,fun _ => firm⟩⟩
  | symm _ ih =>
    obtain ⟨_,r⟩ := ih
    exact ⟨_,r.symm⟩
  | trans _ _ i j =>
    obtain ⟨_,r⟩ := i
    obtain ⟨_,s⟩ := j
    exact ⟨_,r.trans s⟩

private theorem punt [Haul.Ready] (h : Primed U p s F m) : Punt (x.harbor U F m) :=
  fun u v => of_spools h (spindle h.aboard h.ne _ u v (r := fun _ => ⊤)
    (.of_forall fun _ => Store.bank_top _))

end Punts

variable [TowKit]
variable {a b : Batch (x.machine m).N} {q : Qty} {c : ℝ} {d : I → Marker}
variable {y w w' : I → Qty}
variable {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (x.lamp m) Z} {P : Qty → Prop}

local notation "X" => x.harbor U F m

-- Permit slightly different formulas for the masses.
private theorem push_pull (h : Primed U p s F m)
    (live : Live (m.station U F) r P) (wd : P q)
    (u : Ship X q a w d c) {c'} (v : Ship X q b w' d c')
    (eq : weight (X).M a =ᶠ[U.f] weight (X).M b)
    (le : ∀ᶠ i in U.f, w i ≤ w' i)
    {f : Tape (x.machine m) a b} (g : f.Glides U) (z : Z) :
    (mealMap U (x.lamp m) f).push (r.k q a z) = r.k q b z ∧
    (mealMap U (x.lamp m) f).pull (r.k q b z) = r.k q a z := by
  have ec : c = c' := tendsto_nhds_unique (u.mass.congr' (eq.mul (.refl ..))) v.mass
  subst c'
  obtain ⟨i,k,e⟩ := skiff_glide h u v le f g
  rw [e, ← live.skiff wd k z]
  exact ⟨rfl,i.hom_isIso.monic.pull_push _⟩

variable {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable {π : (W.bind V).Reindex U}
variable {r' : ∀ j, Recipe (V j) (rowLamp π x m j) Z} {qs : J → Qty}
variable {R : J → Qty → Prop}

private abbrev sliceTape (π : (W.bind V).Reindex U)
    (f : Tape (x.machine m) a b) (j : J) :
    Tape (rowMachine π x m j) (rowBatch π x m a j) (rowBatch π x m b j) :=
  fun k => f.val (slice π j k)

omit [Serre.Available] [TowKit] in
private theorem glides (π : (W.bind V).Reindex U) {f : Tape (x.machine m) a b}
    (g : f.Glides U) :
    ∀ᶠ j in W.f, (sliceTape π f j).Glides (V j) := by
  refine (slice_eventually π g).mono (fun j h => h.mono ?_)
  rintro _ (⟨A,B,D,E,⟨s,p⟩,⟨t,q⟩,v,m,⟨dg,off⟩⟩|iso)
  · exact .inl ⟨A,B,D,E,⟨s,p⟩,⟨t,q⟩,v,m,⟨dg,off⟩⟩
  exact .inr iso

private def Arrived (r : Recipe U (x.lamp m) Z)
    (r' : ∀ j, Recipe (V j) (rowLamp π x m j) Z) (q : Qty) (qs : J → Qty)
    (a : Batch (x.machine m).N) (z : Z) :=
  Settles (fun i => (x i).lamp.H) π (glow (x.lamp m) a)
    (r.k q a z) (fun j => (r' j).k (qs j) (rowBatch π x m a j) z)

section Voyage

variable (hp : Primed U p s F m)
variable (rp : ∀ᶠ j in W.f, Primed (V j) (rowButtons π p j) s F (rowRecords π m j))
variable (app : ∀ᶠ j in W.f, Approaches (V j) F (fun k => y (slice π j k)) (qs j))
variable {l : I → Lane} (o : Opening U m.kit F l) {v₀ : I → ℝ}

include rp app o

omit [TowKit] in
private theorem appJetty (h : w = y ∨ w = snip l y) :
    ∀ᶠ j in W.f, Approaches (V j) F (fun k => w (slice π j k)) (qs j) := by
  rcases h with rfl|rfl
  · exact app
  filter_upwards [rp, app, slice_eventually π o.2,
    slice_eventually π (o.1.eventually (eventually_gt_atTop 0))] with j r yApp st pos
  have grow := growing_of_has r.aboard.stock.inflating r.ne (st.mono fun _ h => h.has) pos
  have n := Near.from_approach (s := rowStation π F m j) yApp r.adjusted.pad
  exact (n.ramp_snip grow).near.to_approach r.geo.cal.pad

variable (L : Live (m.station U F) r P) (wd : P q)
variable (L' : ∀ᶠ j in W.f, Live (rowStation π F m j) (r' j) (R j))
variable (wd' : ∀ᶠ j in W.f, R j (qs j) ∧ F.White (qs j))

include hp L wd L' wd'

private theorem arrived_glide (u : Jetty X q y d c l v₀ a w)
    (v : Jetty X q y d c l v₀ b w')
    (le : ∀ᶠ i in U.f, w i ≤ w' i)
    {f : Tape (x.machine m) a b} (g : f.Glides U) (z : Z) :
    Arrived r r' q qs a z ↔ Arrived r r' q qs b z := by
  have eq := u.2.2.trans v.2.2.symm
  obtain ⟨push,pull⟩ := push_pull hp L wd u.1 v.1 eq le g z
  have rows : ∀ᶠ j in W.f,
      let F := mealMap (V j) (rowLamp π x m j) (sliceTape π f j)
      let k := fun e => (r' j).k (qs j) (rowBatch π x m e j) z
      F.push (k a) = k b ∧ F.pull (k b) = k a := by
    obtain ⟨_,_,A⟩ := sampleSwell π u.1
    obtain ⟨_,_,B⟩ := sampleSwell π v.1
    filter_upwards [rp,L',wd',glides π g,slice_eventually π le,slice_eventually π eq,A,B,
      appJetty rp app o u.2.1, appJetty rp app o v.2.1] with _ h L w g le eq a b x y
    exact push_pull h L w.1 (a w.2 x) (b w.2 y) eq le g z
  have ha := hp.geo.holds u.1
  have hb := hp.geo.holds v.1
  unfold Arrived
  constructor <;> intro h
  · rw [← push]
    exact (h.push (Y := glow _ b) (f.map _) ha hb).congr (rows.mono fun _ => And.left)
  rw [← pull]
  exact (h.pull («X» := glow _ a) (f.map _) ha hb).congr (rows.mono fun _ => And.right)

private theorem arrived_track
    (tr : Tow.Track U (fun _ => ⊤) (Jetty X q y d c l v₀) a w b w') (z : Z) :
    Arrived r r' q qs a z ↔ Arrived r r' q qs b z := by
  induction tr with
  | step f u v le _ g => exact arrived_glide hp rp app o L wd L' wd' u v le g z
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

end Voyage

public theorem coast_of_tow [Haul.Ready] : Coast where
  paths h := ⟨moored h, punt h⟩
  sample_high := by
    intro K _ I S x U p s F m J W N V π Z _ r r' ink ink' w P R
      hp rp fares L L' b b' sail q qs a y d c wide u app z
    obtain ⟨wd,wd'⟩ := fares q qs wide
    by_cases pos : 0 < c
    swap
    · apply Settles.vanish (hp.geo.holds u)
      refine le_antisymm ((hp.geo.worth.price u).le.trans ?_) ((len _).nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp pos) (hp.geo.pos u.white).le

    obtain ⟨t,rfl,_,v,e,_,o,tr⟩ := quay hp u pos
    apply (arrived_track hp rp app o L wd L' wd' tr z).mpr
    have rows : ∀ᶠ j in W.f, (t.resize (slice π j) (qs j)).Valid (rowHarbor π x F m j) := by
      filter_upwards [sampleBuoy π v,wd',app,slice_eventually π e] with j f w a e
      exact f w.2 (a.congr (e.mono fun _ h => h.symm))

    unfold Arrived
    rw [← b t v wd z]
    refine (sail t wide v rows z).congr ?_
    filter_upwards [b',rows,wd'] with _ h v w
    exact h _ v w.1 z

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
