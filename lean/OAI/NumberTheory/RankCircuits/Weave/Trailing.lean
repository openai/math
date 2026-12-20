/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Weave.Tail
public import OAI.NumberTheory.RankCircuits.SQ.RawPts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Trailing

variable {G : Scale}

structure Trail (g : Scale) (f d : G.R → G.R) : Prop where
  legal : Legal f
  legal_d : Legal d
  left : ∃ a : G.R, g.Mod a ∧ ∀ x, x ≤ a → f x = 0
  smooth : ∃ c : G.R, ∀ x y, |f y - f x - 2*(y-x)*d x| ≤ c * (y-x)^2

variable {g : Scale} {f d p e : G.R → G.R}

theorem Trail.add (h : Trail g f d) (k : Trail g p e) :
    Trail g (fun t => f t + p t) (fun t => d t + e t) where
  legal := by have hf : Legal f := h.legal; have : Legal p := k.legal; legal
  legal_d := by have hf : Legal d := h.legal_d; have : Legal e := k.legal_d; legal
  left := by
    obtain ⟨a,m,u⟩ := h.left
    obtain ⟨b,n,v⟩ := k.left
    exact ⟨min a b,by rtrop,fun x l => by rw [u _ (le_min_iff.mp l).1,v _ (le_min_iff.mp l).2,add_zero]⟩
  smooth := by
    obtain ⟨a,u⟩ := h.smooth
    obtain ⟨b,v⟩ := k.smooth
    exact ⟨a+b,fun x y => by cash only [u x y, v x y]⟩

theorem Trail.mul (h : Trail g f d) (r) :
    Trail g (fun t => r*f t) (fun t => r*d t) where
  legal := by have : Legal f := h.legal; legal
  legal_d := by have : Legal d := h.legal_d; legal
  left := by
    obtain ⟨a,m,u⟩ := h.left
    exact ⟨a,m,fun x l => by rw [u x l, mul_zero]⟩
  smooth := by
    obtain ⟨a,u⟩ := h.smooth
    exact ⟨|r| * a,fun x y => by cash only [u x y]⟩

theorem Trail.sub (h : Trail g f d) (k : Trail g p e) :
    Trail g (fun t => f t - p t) (fun t => d t - e t) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

theorem Trail.ale_zero (h : Trail g f d) (b : G.R) (m : g.Mod b)
    (u : ∀ t : G.R, g.Mod t → t ≤ b → (d t).val ≤ₐ[g.v] 0) :
    (f b).val ≤ₐ[g.v] 0 := by
  obtain ⟨a,m',l⟩ := h.left
  rcases le_total b a with s|s
  · rtrop [l b s]
  have ld := h.legal_d
  obtain ⟨t,-,hi⟩ := (Scale.covered_Icc (fun _ : fixed Unit => a) (fun _ => b)
    (by legal) (by legal) (fun _ => s)).max (fun _ x => d x) (by legal)
  let r := d (t (std ()))
  have bounds : a ≤ t (std ()) ∧ (t (std ())).val ≤ b := (t (std ())).property
  have er : r.val ≤ₐ[g.v] 0 := u _ (by rtrop) bounds.2
  have v : f b - 2*r*b ≤ f a - 2*r*a := by
    have lf : Legal f := h.legal
    obtain ⟨c,diff⟩ := h.smooth
    apply Scale.mean_value_sq s (fun x => f x - 2*r*x) (by legal) c
    intro x y hx hxy hy
    have q : d x ≤ r := hi (std ()) ⟨x,hx,hxy.trans hy⟩
    cash only [q,hxy,diff x y]
  have : f b ≤ 2*r*(b-a) := by cash only [v,l a le_rfl]
  rtrop

theorem Trail.ale (h : Trail g f d) (k : Trail g p e) (b : G.R) (m : g.Mod b)
    (u : ∀ t : G.R, g.Mod t → t ≤ b → (d t).val ≤ₐ[g.v] (e t).val) :
    (f b).val ≤ₐ[g.v] (p b).val := by
  rtrop [(h.sub k).ale_zero b m (fun t a l => by rtrop [u t a l])]

theorem Trail.aeq (h : Trail g f d) (k : Trail g p e) (b : G.R) (m : g.Mod b)
    (u : ∀ t : G.R, g.Mod t → t ≤ b → (d t).val =ₐ[g.v] (e t).val) :
    (f b).val =ₐ[g.v] (p b).val := by
  rtrop [h.ale k b m (fun t a l => by rtrop [u t a l]),
    k.ale h b m (fun t a l => by rtrop [u t a l])]

def Trails (g : Scale) (x : G.R) (d : G.R → G.R) :=
  ∃ f, Trail g f d ∧ f 0 = x

variable {x y : G.R}

theorem Trails.add : Trails g x d → Trails g y e → Trails g (x+y) (fun t => d t+e t) := by
  rintro ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
  exact ⟨_,h.add k,rfl⟩

theorem Trails.mul : Trails g x d → ∀ r, Trails g (r*x) (fun t => r*d t) := by
  rintro ⟨_,h,rfl⟩ r
  exact ⟨_,h.mul r,rfl⟩

theorem Trails.ale : Trails g x d → Trails g y e →
    (∀ t : G.R, g.Mod t → t ≤ 0 → (d t).val ≤ₐ[g.v] (e t).val) → x.val ≤ₐ[g.v] y.val := by
  rintro ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
  exact h.ale k 0 (by rtrop)

theorem Trails.aeq : Trails g x d → Trails g y e →
    (∀ t : G.R, g.Mod t → t ≤ 0 → (d t).val =ₐ[g.v] (e t).val) → x.val =ₐ[g.v] y.val := by
  rintro ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
  exact h.aeq k 0 (by rtrop)

theorem tail {A : Arena G} {V : A.Obj} {X Y : V.Pt} {a b}
    (hx : X.box a) (hy : Y.box b) (ma : g.Mod a) (mb : g.Mod b) :
    Trail g (fun t => X.tail Y t ^ 2) (X.owe Y) where
  legal := by legal
  legal_d := by legal
  left := ⟨-a-b,by rtrop,fun t l => by rw [hx.tail_zero hy (by cash)]; ring⟩
  smooth := ⟨V.mass,fun x y => by cash only [X.tail_sq_lower Y x y,X.tail_sq_upper Y x y]⟩

theorem d_sq {A : Arena G} {V : A.Obj} {X Y : V.Pt} {a b}
    (hx : X.box a) (hy : Y.box b) (ma : g.Mod a) (mb : g.Mod b) :
    Trails g (X.d Y ^ 2) (fun t => X.owe Y t + Y.owe X t) :=
  ⟨_,(tail hx hy ma mb).add (tail hy hx mb ma), by simpa using X.tail_sum Y 0⟩

variable {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y : V.Flag}

theorem raw_box (hx : X.Fits g) : ∃ a : G.R, X.finePt.box a ∧ g.Mod a := by
  rcases le_total g G with m|m
  · obtain ⟨b,l,f⟩ := hx
    exact ⟨G.res b,f.finePt (by trop),by rtrop⟩
  · obtain ⟨a,-,h⟩ := X.finePt.exists_box
    exact ⟨a,h,by rtrop⟩

theorem unit_box (hx : X.Fits g) : ∃ a : G.R, X.unitPt.box a ∧ g.Mod a := by
  rcases le_total g G with m|m
  · obtain ⟨b,l,f⟩ := hx
    exact ⟨G.res b,f.unitPt (by trop),by rtrop⟩
  · obtain ⟨a,-,h⟩ := X.unitPt.exists_box
    exact ⟨a,h,by rtrop⟩

theorem trail_tail (hx : X.Fits g) (hy : Y.Fits g) :
    Trail g (fun t => X.tail Y t ^ 2) (X.owe Y) := by
  obtain ⟨_,h,m⟩ := raw_box hx; obtain ⟨_,k,n⟩ := raw_box hy
  exact tail h k m n

theorem trails_d (hx : X.Fits g) (hy : Y.Fits g) :
    Trails g (X.d Y ^ 2) (fun t => X.owe Y t + Y.owe X t) := by
  obtain ⟨_,h,m⟩ := raw_box hx; obtain ⟨_,k,n⟩ := raw_box hy
  exact d_sq h k m n

theorem trail_ntail (hx : X.Fits g) (hy : Y.Fits g) :
    Trail g (fun t => X.ntail Y t ^ 2) (X.nowe Y) := by
  obtain ⟨_,h,m⟩ := unit_box hx; obtain ⟨_,k,n⟩ := unit_box hy
  exact tail h k m n

theorem trails_nd (hx : X.Fits g) (hy : Y.Fits g) :
    Trails g (X.nd Y ^ 2) (fun t => X.nowe Y t + Y.nowe X t) := by
  obtain ⟨_,h,m⟩ := unit_box hx; obtain ⟨_,k,n⟩ := unit_box hy
  exact d_sq h k m n

end Trailing
end OAI.NumberTheory.RankCircuits.Square
