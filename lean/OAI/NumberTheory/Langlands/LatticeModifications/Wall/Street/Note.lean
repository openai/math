module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Air

/-!
# Gauge fixing over a slip algebra
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic
variable {A B : R.Alg}
  {O : Layer S} {T : Trait S} {M : Model O T} {c : S.Center}
  {u : EStamp M.gd} {x : M.space A} {d : Dock R.p A} {k : ℕ}

lemma Spark.replace {γ γ' : Glow d k} {z z' : d.A} {v : c.profile.VertexData d.A}
    {h : Cleared c.a z v} {h' : Cleared c.a z' v} {C : Type} [CommRing C]
    {p : d.Slip k →+* C} {s : Stave c.profile c.a C}
    (hs : Spark h γ p s) (hz : z = z') (he : @γ = @γ') : Spark h' γ' p s := by
  cases hz; cases he; exact hs

namespace Radio

variable (ρ : Radio c M u k) [PerfectRing A R.p] (hr : u.ideal.val x ≤ Ideal.span {d.r})
    {C D : Type} [CommRing C] [CommRing D] (p : d.Slip k →+* C)

lemma exists_note : ∃ s, ∀ y (hy : Sound M x y),
    Spark (ρ.medium.clear x d hr y hy) (ρ.glow hr) p s := by
  obtain ⟨y, hy⟩ := ρ.medium.sound x
  obtain ⟨g, hg⟩ := ρ.tune hr hy
  have hs : Spark (ρ.medium.clear x d hr y hy) (ρ.glow hr) p _ := ⟨g,hg,rfl⟩
  exact ⟨_, fun y' hy' => hs.near _ (ρ.medium.dvd hr)
    (Dock.part_precision (by exact_mod_cast ρ.medium.high) (hy.trans hy'.symm))⟩

def note : Stave c.profile c.a C :=
  (ρ.exists_note hr p).choose

lemma spark {y} (hy : Sound M x y) :
    Spark (ρ.medium.clear x d hr y hy) (ρ.glow hr) p (ρ.note hr p) :=
  (ρ.exists_note hr p).choose_spec y hy

lemma note_x {y} (hy : Sound M x y) :
    (ρ.note hr p).x = VertexData.map (p.comp (d.token k).pay) (d.part c.i y) := by
  obtain ⟨_, _, h⟩ := ρ.spark hr p hy
  rw [←h]; rfl

lemma map_note (f : C →+* D) :
    Stave.map f (ρ.note hr p) = ρ.note hr (f.comp p) := by
  obtain ⟨y, hy⟩ := ρ.medium.sound x
  exact ((ρ.spark hr p hy).map f).eq (ρ.spark _ _ hy)

lemma move_note [PerfectRing B R.p] {x' : M.space B} {e : Dock R.p B}
    (hr' : u.ideal.val x' ≤ Ideal.span {e.r}) (q : e.Slip k →+* C)
    (f : A ⟶ B) (hx : M.space.map f x = x') (hf : e.r ∣ f d.r)
    (hp : ∀ w, p (d.print k w) = q (e.print k (WittVector.map f.hom.toRingHom w))) :
    ρ.note hr p = ρ.note hr' q := by
  subst x'
  obtain ⟨y, hy⟩ := ρ.medium.sound x
  refine Spark.eq ?_ (ρ.spark hr' q (hy.map f))
  refine (ρ.spark hr p hy).move _ f hf ?_ (Dock.part_move ..) ?_ _ ?_
  · rw [Dock.along_bar]
    exact congrArg _ (map_frequency f)
  · intro _ _ g _ _
    unfold glow
    congr 1
    exact M.space.map_comp ..
  · refine RingHom.ext fun w => ?_
    obtain ⟨w, rfl⟩ := d.print_surj k w
    rw [RingHom.comp_apply, Dock.along_print, hp]

lemma same_note {O' : Layer S} {M' : Model O' T} {u' : EStamp M'.gd}
    (ρ' : Radio c M' u' k) {x' : M'.space A}
    (hr' : u'.ideal.val x' ≤ Ideal.span {d.r})
    (hp : M.param.val x = M'.param.val x')
    {y} (hy : Sound M x y) (hy' : Sound M' x' y)
    (he : ∀ {B : R.Alg} [PerfectRing B R.p] (f : A ⟶ B), f d.r = 0 →
      ∀ h h', ρ.send (M.space.map f x) h = ρ'.send (M'.space.map f x') h') :
    ρ.note hr p = ρ'.note hr' p := by
  refine Spark.eq ?_ (ρ'.spark _ _ hy')
  refine (ρ.spark hr p hy).replace ?_ ?_
  · rw [frequency, hp]
  · funext B _ f hf
    exact he f hf _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio
