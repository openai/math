/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Route

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
variable {S A I B : Obj.{0}}

@[internal] def lap (p : HP S A) (k : S ⟶ᵢ I) (d : A ⟶ᵢ A) : S ⟶ᵢ I :=
  ★(fun s => k (p.put s (d (p.get s))))

@[internal] def atPort (p : HP S A) (k : S ⟶ᵢ I) (i : A) : S ⟶ᵢ I :=
  lap p k (iconst A i)

lemma lap_apply (p : HP S A) (k : S ⟶ᵢ I) (d : A ⟶ᵢ A) (s : S) :
    lap p k d s = k (hpPut p s (d (p s))) := by standardize; rfl

lemma atPort_apply (p : HP S A) (k : S ⟶ᵢ I) (i : A) (s : S) :
    atPort p k i s = k (hpPut p s i) := by standardize; rfl

lemma atPort_put (p : HP S A) (f : A ⟶ᵢ I) (i : A) :
    atPort p (icomp f (hpGet p)) i = iconst S (f i) := by
  standardize; funext; simp

lemma lap_iid (p : HP S A) (k : S ⟶ᵢ I) :
    lap p k (iid A) = k := by standardize; funext; simp


lemma hpFree.atPort {p : HP S A} {k : S ⟶ᵢ I}
    (h : hpFree p k) (i : A) : atPort p k i = k := by
  standardize with h; exact funext fun _ => h ..

lemma Fits.lap {d e : A ⟶ᵢ A} {P : zMat A} (h : Fits P d e)
    (p : HP S A) (k : S ⟶ᵢ I) :
    Fits (hpInf p P) (lap p k d) (lap p k e) := by
  standardize with h
  intro i j hp
  unfold Port.infM at hp
  have hf := p.fiber_of_vary_ne _ hp
  rw [p.vary_of_fiber _ hf] at hp
  dsimp only; rw [h _ _ hp, hf.put]

lemma hpFree.lap {x : HP S B} {k : S ⟶ᵢ I} (hk : hpFree x k)
    {p : HP S A} (h : hpOrth x p) (d : A ⟶ᵢ A) :
    hpFree x (lap p k d) := by
  standardize with hk h
  intro s a; dsimp only; rw [h.free,h.put,hk]


variable {k : S ⟶ᵢ fixed ℤ}

lemma LoadsRaw.lap (h : LoadsRaw k) (p : HP S A) (d : A ⟶ᵢ A) :
    LoadsRaw (lap p k d) := by intro s; rw [lap_apply]; exact h _

variable {m : ℕˢ} {x : HP S (HFin m)}

lemma Ready.lap (h : Ready x k) {p : HP S A} (g : hpOrth x p) (d : A ⟶ᵢ A) :
    Ready x (lap p k d) :=
  ⟨h.vol, by intro s; rw [lap_apply]; exact h.loads _, h.free.lap g d⟩


variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} {b : Board S X}

set_option synthInstance.maxSize 4096

/-- Unpack any family of Fit-respecting operators at the whole board. -/
lemma route_of_fits (k : S ⟶ᵢ I) (F : (S ⟶ᵢ I) → X.Aut) (lf : Legal F)
    (hf : ∀ (d e : S ⟶ᵢ S) P, zHt P = 0 →
      Fits P (icomp k d) (icomp k e) →
      SemiconjBy (b.seat P) (F (icomp k d)).hom (F (icomp k e)).hom) :
    Route b (F k) (fun i => F (iconst S (k i))) := by
  refine ⟨fun d => F (icomp k d), by legal,
    fun d e P hp h => hf d e P hp (h.map k), ?_, ?_⟩
  · congr 1; standardize; rfl
  · funext i; congr 1; standardize; rfl

lemma route_at (p : HP S A) (k : S ⟶ᵢ I) (F : (S ⟶ᵢ I) → X.Aut) (lf : Legal F)
    (hf : ∀ d e P, zHt P = 0 →
      Fits (hpInf p P) (lap p k d) (lap p k e) →
      SemiconjBy (b.seat (hpInf p P)) (F (lap p k d)).hom (F (lap p k e)).hom) :
    Route (b.focus p) (F k) (fun i => F (atPort p k i)) :=
  ⟨fun d => F (lap p k d), by legal,
    fun d e P hp h => hf d e P hp (h.lap p k), by simp only [lap_iid],rfl⟩


namespace Board.Tuned

variable [HIdx S] {a : Dial S X} (h : b.Tuned a)
include h

lemma route (hk : LoadsRaw k) : Route b (a k) (fun i => a (iconst S (k i))) := by
  refine route_of_fits k a (by legal) ?_
  have l (d : S ⟶ᵢ S) : LoadsRaw (icomp k d) := by
    intro s; rw [icomp_apply]; exact hk _
  exact fun d e _ hp => h.fits (by trop only [hp]) (l d) (l e)

variable [HIdx A]

lemma route_port (hk : LoadsRaw k) (p : HP S A) :
    Route (b.focus p) (a k) (fun i => a (atPort p k i)) :=
  route_at p k a (by legal) fun d e _ hp =>
    h.fits (LoadsMat.inf p (by trop only [hp])) (hk.lap p d) (hk.lap p e)

variable {p : HP S A}

lemma route_move (hk : Ready x k) (g : hpOrth x p) :
    Route (b.focus p) (b.move a x k) (fun i => b.move a x (atPort p k i)) :=
  route_at p k _ (by legal) fun d e _ hp =>
    h.fits_move (hk.lap g d) (hk.lap g e) g (by trop only [hp])

lemma route_glide {w : S ⟶ᵢ fixed ℝ} (hk : Ready x (tickMany w)) (g : hpOrth x p) :
    Route (b.focus p) (b.glide a x w) (fun i => b.glide a x (atPort p w i)) := by
  have e (i : A) : tickMany (atPort p w i) = atPort p (tickMany w) i := by standardize; rfl
  simp only [glide,e]
  exact h.route_move hk g

end Board.Tuned
end OAI.NumberTheory.RankCircuits.Pas
