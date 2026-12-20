module

public import OAI.NumberTheory.RankCircuits.DeskTheory.ReelProduct

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

def rebase (x : Reel C Ω α) (f : α → β) (d : Clock → ℝ) : Reel C Ω β where
  shot s := Shot.shift (d s) (x.shot s)
  port := f ∘ x.port

variable {x y z : Reel C Ω α} {f : α → β} {d : Clock → ℝ} {s : Clock}

@[simp] lemma rebase_shot :
    (x.rebase f d).shot s = Shot.shift (d s) (x.shot s) := rfl
@[simp] lemma rebase_port : (x.rebase f d).port = f ∘ x.port := rfl

lemma Joined.rebase (j : Joined x y z) (f : α → β) {d e g : Clock → ℝ}
    (h : ∀ s t, g (s+t) = d s + e t) :
    Joined (x.rebase f d) (y.rebase f e) (z.rebase f g) :=
  ⟨by simp [j.left],by simp [j.right],fun hs ht => by
    simp only [rebase_shot,h]; exact (j.adv hs ht).shift ..⟩

lemma Scaled.rebase {r : ℝ} (j : Scaled x y r) (f : α → β) {d e : Clock → ℝ}
    (h : ∀ s, e (r • s) = r * d s) :
    Scaled (x.rebase f d) (y.rebase f e) r :=
  ⟨by simp [j.port],fun hs => by rw [rebase_shot,rebase_shot,h,j.eq hs,Shot.scale_shift]⟩

def placeAt (x : Reel C Ω α) (t : ℝ) : Reel C Ω α := x.rebase id (fun _ => t)

variable {a b : ℝ}

@[simp] lemma placeAt_shot : (x.placeAt a).shot s = Shot.shift a (x.shot s) := rfl
@[simp] lemma placeAt_port : (x.placeAt a).port = x.port := rfl

@[simp] lemma placeAt_zero : x.placeAt 0 = x :=
  Reel.ext (funext fun _ => Shot.shift_zero) rfl

lemma placeAt_placeAt : (x.placeAt a).placeAt b = x.placeAt (a+b) :=
  Reel.ext (funext fun _ => Shot.shift_shift) rfl

lemma placeAt_prod {y : Reel C Ω' β} :
    (x.prod y).placeAt a = (x.placeAt a).prod (y.placeAt a) :=
  Reel.ext (funext fun _ => Shot.shift_prod) rfl

lemma Joined.placeAt (j : Joined x y z) (a b : ℝ) :
    Joined (x.placeAt a) (y.placeAt b) (z.placeAt (a+b)) :=
  j.rebase id fun _ _ => rfl

lemma Scaled.placeAt {r : ℝ} (j : Scaled x y r) (a : ℝ) :
    Scaled (x.placeAt a) (y.placeAt (r*a)) r :=
  j.rebase id fun _ => rfl

lemma Iso.placeAt {y : Reel C Ω' β} {e E} (h : x.Iso y e E) (a : ℝ) :
    (x.placeAt a).Iso (y.placeAt a) e E :=
  ⟨fun _ => by rw [placeAt_shot,placeAt_shot,h.shot,Shot.pull_shift],h.port⟩

lemma placeAt_trial {T : Config S K α} :
    (x.placeAt a).trial (shift a T) s = Shot.shift a (x.trial T s) := by
  ext1
  · simp [pull_shift]
  · rfl

variable [Finite Ω] [Nonempty Ω]

lemma Pulse.rebase (hx : x.Pulse) (f : α → β) (hd : Light d) :
    (x.rebase f d).Pulse where
  light := hd.combine hx.light (fun t u => Shot.shift t u)
  valid hs := (valid_shift _).mpr (hx.valid hs)
  capture a := by
    refine (hx.capture a).congr' ?_
    filter_upwards [eventually_ge a] with s hs
    exact (Shot.shift_bill _ (hx.valid (sub_nonneg.mpr hs)) _).symm

lemma Stock.rebase (hx : x.Stock) (hf : Function.Surjective f)
    (hd : Light d) (hp : (x.rebase f d).Ported)
    (ha : ∀ s t, d (s+t) = d s + d t)
    (hh : ∀ (r : ℝ) s, d (r • s) = r * d s) :
    (x.rebase f d).Stock :=
  ⟨hx.toPulse.rebase _ hd,hf.comp hx.onto,hp,hx.joined.rebase _ ha,
    fun r hr _ hs => ((hx.hom.scaled hr).rebase f (hh r)).eq hs⟩

lemma Roll.rebase_base (hx : x.Roll) (hy : (x.rebase f d).Roll) (v : Flavor K) :
    (x.rebase f d).price v 0 = x.price v 0 := by
  apply tendsto_nhds_unique (hy.tendsto_base v)
  refine (hx.tendsto_base v).congr' ?_
  exact (eventually_ge 0).mono fun _ hs => (Shot.shift_bill _ (hx.valid hs) _).symm

lemma Pulse.placeAt (hx : x.Pulse) (a : ℝ) : (x.placeAt a).Pulse :=
  hx.rebase _ (.const _)

lemma Reaches.placeAt (h : x.Reaches z) (a : ℝ) :
    (x.placeAt a).Reaches (z.placeAt a) := by
  obtain ⟨y,hp,ho,j⟩ := h
  exact ⟨y,hp,ho,by simpa using j.placeAt a 0⟩

lemma Roll.placeAt (hx : x.Roll) (a : ℝ) : (x.placeAt a).Roll :=
  ⟨hx.toPulse.placeAt _,hx.reaches.placeAt _⟩

lemma Roll.placeAt_price (hx : x.Roll) (a : ℝ) (v : Flavor K)
    {T : Config S K α} (hT : T.Good) :
    (x.placeAt a).price v (shift a T) = x.price v T := by
  apply tendsto_nhds_unique ((hx.placeAt a).tendsto v ((good_shift _).mpr hT))
  refine (hx.tendsto v hT).congr' ?_
  filter_upwards [eventually_ge 0] with s hs
  rw [placeAt_trial,Shot.shift_bill _ (hx.trial_valid hT hs)]

lemma Roll.placeAt_base (hx : x.Roll) (a : ℝ) (v : Flavor K) :
    (x.placeAt a).price v 0 = x.price v 0 := by
  simpa using hx.placeAt_price a v good_zero

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
