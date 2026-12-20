module

public import OAI.NumberTheory.RankCircuits.Collision.Levy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly.Chart
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Collision

variable {D : Dial} (C : Chart D)


abbrev Post := ISub (ppred C.Hit)

lemma posted (x : C.Post) : C.Hit (ival x) :=
  (mem_ppred C.hit_legal _).mp (ival_mem x)

def post (a) (h : C.Hit a) : C.Post :=
  isub a ((mem_ppred C.hit_legal a).mpr h)

lemma post_val (a h) : ival (C.post a h) = a := ival_isub ..

@[legal] theorem legal_post : Legal C.post := by unfold post; legal

variable {G : Scale}
open scoped Classical

lemma small [G.Small D.Arc] : G.Small C.Post := by infer_instance

lemma sum_posts [G.Small D.Arc] {f : D.Arc → G.R} (hf : Legal f)
    (z : ∀ a, ¬ C.Hit a → f a = 0) :
    Scale.sum f = Scale.sum fun x : C.Post => f (ival x) := by
  rw [Scale.sum_subtype (fun _ => HFinset.mem_ofPred.symm) hf]
  symm
  apply Scale.sumOn_subset hf
  · intro i _; exact HFinset.mem_univ i
  intro i _ hi; apply z; rw [HFinset.mem_ofPred,mem_ppred C.hit_legal] at hi; exact hi


open Window

lemma harvest_posts [G.Small D.Arc] (d : Recipe) (χ : Color)
    {S θ} (F : Fleet D S θ) (hp : C.p.1 ∈ S)
    (A : C.Post → G.R) (hA : Legal A) (hn : ∀ a, 0 ≤ₐ[2] A a)
    (h : ∀ x n, C.rise (ival x) = std n →
      HasSt (C.lo (ival x)) (C.x n (ival x)) →
      HasSt (C.hi (ival x)) (C.y n (ival x)) →
      G.ofReal ((F.rib _ hp).sample (C.token d χ θ) n (ival x)) ≤ₐ[2] A x) :
    G.ofReal (C.q.reward C.r d F.tracks χ C.p / d.N^2)
      ≤ₐ[2] Scale.sum fun x => G.res C.mesh.ℓ * A x := by
  let B (a) := if h : C.Hit a then A (C.post a h) else 0
  have leg : Legal B := by unfold B; legal
  have h0 := C.harvest d χ F hp B leg (by
    intro a; dsimp [B]; split
    · exact hn _
    trop) (by
      intro a n hit
      rw [show B a = A (C.post a hit) from dite_eq_left hit]
      simpa only [post_val] using h (C.post a hit) n)

  rw [C.mesh.weigh_r B leg] at h0
  rw [C.sum_posts (by legal) (by intro a ha; simp [B,ha])] at h0
  have eq x : B (ival x) = A x := by
    rw [show B (ival x) = _ from dite_eq_left (C.posted x)]
    exact congrArg A (ival_inj (C.post_val _ _))
  simpa only [eq] using h0

end OAI.NumberTheory.RankCircuits.Assembly.Chart
