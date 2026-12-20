module

public import OAI.NumberTheory.ShaFiniteness.Direct.Warp
public import OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity

/-! Cost-independent transport identities for flags. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Stage Obj Function

variable {C : Stage} [C.Full] {V : C.Obj} (f : V ⟶ₒ V) [FlagTheory.{1}]

@[simp] lemma gap_warp (x y : F V.Cut) :
    gap (warp f x) (warp f y) = gap x y :=
  ((warpIso f).embed.gap_push x y).trans (one_mul _)

@[simp] lemma gap_unwarp (x y : F V.Cut) :
    gap (unwarp f x) (unwarp f y) = gap x y := by
  rw [← gap_warp f, warp_unwarp, warp_unwarp]

@[simp] lemma d1_warp (x y : F V.Cut) :
    d1 (warp f x) (warp f y) = d1 x y := by simp [d1]

@[simp] lemma d1_unwarp (x y : F V.Cut) :
    d1 (unwarp f x) (unwarp f y) = d1 x y := by simp [d1]

@[simp] lemma len_warp (x : F V.Cut) : len (warp f x) = len x :=
  ((warpIso f).embed.len_push x).trans (one_mul _)

@[simp] lemma len_unwarp (x : F V.Cut) : len (unwarp f x) = len x := by
  rw [← len_warp f, warp_unwarp]

variable {x : F V.Cut} {D : Set V.Cut} {a b : ℝ}

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.InCap.warp (h : InCap a b x) : InCap a b (warp f x) :=
  ⟨by simpa only [warp_anchor] using warp_mono f h.1,
   by simpa only [warp_anchor] using warp_mono f h.2⟩

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.InCap.unwarp (h : InCap a b x) : InCap a b (unwarp f x) :=
  ⟨by simpa only [unwarp_anchor] using unwarp_mono f h.1,
   by simpa only [unwarp_anchor] using unwarp_mono f h.2⟩

lemma Simple.warp (h : Simple x) : Simple (warp f x) :=
  h.push (warpIso f).toPush

lemma Simple.unwarp (h : Simple x) : Simple (unwarp f x) :=
  h.push (warpIso f).symm.toPush

variable {f}

lemma warp_eq_self (hf : ¬Bijective f) (x : F V.Cut) : warp f x = x :=
  cut_ext fun _ => by rw [cut_warpIso, warpIso, dite_eq_right hf, RIso.one_apply]

lemma unwarp_eq_self (hf : ¬Bijective f) (x : F V.Cut) : unwarp f x = x :=
  (warp_eq_self hf _).symm.trans (warp_unwarp f x)

lemma SimpleOn.warp (h : SimpleOn D x) (k : Set.MapsTo f.map D D) :
    SimpleOn D (warp f x) := by
  by_cases hf : Bijective f
  · refine ⟨h.simple.warp _, fun t => ?_⟩
    rw [cut_warp hf]
    exact k (h.mem t)
  · rwa [warp_eq_self hf]

lemma SimpleOn.unwarp (h : SimpleOn D x) (k : Set.MapsTo f.comap D D) :
    SimpleOn D (unwarp f x) := by
  by_cases hf : Bijective f
  · refine ⟨h.simple.unwarp _, fun t => ?_⟩
    rw [cut_unwarp hf]
    exact k (h.mem t)
  · rwa [unwarp_eq_self hf]

variable {g : V ⟶ₒ V}

lemma warp_commute (h : Commute f g) (x : F V.Cut) :
    warp f (warp g x) = warp g (warp f x) := by
  by_cases hf : Bijective f
  · by_cases hg : Bijective g
    · rw [← warp_mul hf hg, h.eq, warp_mul hg hf]
    · rw [warp_eq_self hg, warp_eq_self hg]
  · rw [warp_eq_self hf, warp_eq_self hf]

lemma unwarp_warp_commute (h : Commute f g) (x : F V.Cut) :
    unwarp f (warp g x) = warp g (unwarp f x) := by
  apply (isometry_warp f).injective
  rw [warp_unwarp, warp_commute h, warp_unwarp]

lemma unwarp_commute (h : Commute f g) (x : F V.Cut) :
    unwarp f (unwarp g x) = unwarp g (unwarp f x) := by
  apply (isometry_warp f).injective
  rw [warp_unwarp, ← unwarp_warp_commute h.symm, warp_unwarp]

end OAI.NumberTheory.ShaFiniteness
