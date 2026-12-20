module
public import OAI.NumberTheory.RankCircuits.Crystal.Ringlet
public import OAI.NumberTheory.RankCircuits.Crystal.Pulley
public import OAI.NumberTheory.RankCircuits.Crystal.Pier
public import OAI.NumberTheory.RankCircuits.Lantern.RowColor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA

open Igneous Square Harp

variable {E : EC.Env} {a b : Duet} (h : Adjacent a b)

@[internal] def shunt (E : EC.Env) (b : Duet) : HPerm (Cell E) := ★(Wire.shunt b)

def switcher (E : EC.Env) (b : Duet) := steer (shunt E b)

def swath (b : Duet) : IPred Row := ★(fun k => ∃ j, StdDuet.slot b j = k)

def switchColor (E : EC.Env) (b : Duet) := rowColor E (swath b)

include h in
lemma switcher_patch (w k f) :
    (field E).pm (switcher E b) * play (pluck (ribbon E a w k) f) =
      play (pluck (ribbon E a w k) f) * (field E).pm (switcher E b) := by
  apply NF.pm_transport
  intro x y
  unfold ribbon switcher
  standardize with h
  exact Wire.shunt_patch a _ h ..

lemma switcher_parallel {k} (hk : ∀ j, duetRow b j ≠ k) :
    Parallel k (switcher E b) := by
  unfold switcher
  standardize with hk
  exact Wire.shunt_parallel b hk

lemma switcher_obs {s : Stroke E} (hs : OnRows (swath b) s) (x : Actor E) :
    let y := (switcher E b)⁻¹ (actorShift s x)
    let x' := (switcher E b)⁻¹ x
    ifst y = ifst x' ∧ observe (isnd y) = observe (isnd x') := by
  dsimp only
  have e (y) : (switcher E b)⁻¹ y =
      ipair (ifst y) ((shunt E b)⁻¹ (isnd y)) := by unfold switcher; standardize; rfl
  simp only [e,ifst_ipair,isnd_ipair]
  unfold swath at hs
  standardize with hs
  exact ⟨rfl,Wire.shunt_inv_obs b (s x.1)
    (fun k hk j => hs _ (k,j) (fun ⟨i,e⟩ => hk i e)) x.2⟩

@[internal] def vane (a : Duet) (w : Cols) (i : Iris E) (A : OreM (gust E i.p)) (j : Legs) : Rod E :=
  ★(Wire.vane a w i A j)

lemma vane_color (w : Cols) (i : Iris E) (B : OreM (gust E i.p)) (j : Legs)
    (x : ToneSpace E) :
    vane b w i B j x = vane b w i B j (switchColor E b x) := by
  unfold switchColor swath
  standardize
  exact Wire.vane_congr _ _ _ _ _ rfl (fun k _ => (ite_eq_left (by exact ⟨k,rfl⟩)).symm)

variable [PlaceAPI] (w : Cols) (i : Iris E) (test : TestPrime E i.p)
include test

lemma vane_split (A : OreM (gust E i.p)) (X Y : Weft) (α β j)
    (d : ∀ k, A k j = X k • α + Y k • β) (x) :
    vane a w i A j x =
      grow i (star α) (ribbon E a w X x) + grow i (star β) (ribbon E a w Y x) := by
  have d0 := d 0
  have d1 := d 1
  unfold ribbon
  standardize with test d0 d1
  apply Wire.vane_split a w i A j test ![_,_] ![_,_] α β
  intro k; fin_cases k
  · exact d0
  · exact d1

include h in
lemma vane_pull (P : HPerm (Cell E)) (A B : OreM (gust E i.p))
    (haul : ∀ v, P * (cellShift (thread a (onCord (motor i A) v)) *
      hush (thread b (onCord (motor i B) v))) =
      cellShift (thread b v) * P)
    (j g x y) :
    let Q := steer (P * (shunt E b)⁻¹)
    play (pluck (vane a w i A j + vane b w i B j) g) x y =
      play (pluck (oneRow E (duetRow b j) w) g) (Q x) (Q y) := by
  standardize with h test haul
  exact Wire.vane_pull a w i A j test h B P haul g x y

lemma motor_sink_exists (u f θ) :
    ∃ B, ∀ v, onCord (motor i B) v = castCord (rodder u (dst f) θ i) v := by
  refine ⟨incline (-(slantOre _ u (dst f) θ)), fun v => ?_⟩
  apply arr_ext
  intro j
  rw [onCord_apply,castCord_apply,motor_ramp i test,keel_neg,
    show ∀ f : CoupleAut E, - -f = f by standardize; exact fun _ => neg_neg _]
  rfl

lemma vane_haul (u f θ ρ) (X Y : Weft) (α β j)
    (d : ∀ k, hike E (gust E i.p) u f θ ρ k j = X k • α + Y k • β) :
    let Q := steer (tractor h u f θ ρ i) * (switcher E b)⁻¹
    ∃ v : Rod E, (∀ g x y, play (pluck v g) x y =
      play (pluck (oneRow E (duetRow b j) w) g) (Q x) (Q y)) ∧
      ∀ c, ∃ z, ∀ x, switchColor E b x = c →
        v x = grow i (star α) (ribbon E a w X x) + grow i (star β) (ribbon E a w Y x) + z := by
  unfold switcher
  rw [← steer_inv,← steer_mul]
  obtain ⟨B,sink⟩ := motor_sink_exists i test u f ρ
  let A := hike E (gust E i.p) u f θ ρ
  refine ⟨_,vane_pull h w i test _ A B (fun v => ?_) j,?_⟩
  · rw [sink]
    exact tractor_thread h _ _ _ _ i test v
  · intro c
    refine ⟨vane b w i B j c,fun x hx => ?_⟩
    rw [← vane_split w i test A _ _ _ _ _ d, ← hx, ← vane_color]
    generalize vane .. = v
    standardize; rfl

end OAI.NumberTheory.RankCircuits.Crystal.Deck
