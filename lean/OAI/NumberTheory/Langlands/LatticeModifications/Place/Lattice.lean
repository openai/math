module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Bullet
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.LatticeModifications.LibraryValid
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Visible rectangle pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open Supply ArithmeticShtukas
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}

omit [GenericKit] in
lemma strong (w) : (B.lib S).Strong w where
  toValid := B.rep.valid _ _
  mul_iso h _ := B.rep.lib_mul_isIso _ h

namespace Bullet
variable (b : Bullet B) {u v w : Sigils}

lemma independent : b.sys.Independent := b.showIn.independent

def glue (w) (p : B.Cuts S b.sys u) (q : B.Cuts S b.sys v) : B.Cuts S b.sys w :=
  b.sys.map ((B.lib S).mul u v w) (b.sys.ten.rect p q)

lemma rk_map (p : B.Cuts S b.sys w) : rk (b.map p) = rk p :=
  b.showIn.rk_app p

lemma rk_glue (h : CatWords u v w) (p : B.Cuts S b.sys u)
    (q : B.Cuts S b.sys v) :
    rk (b.glue w p q) = rk p * rk q := by
  have := b.independent
  rw [glue, ← b.sys.rk_rect]
  let iso := ((strong (B := B) (S := S) _).mul_iso h Finset.Subset.rfl).iso
  exact b.sys.rk_map_hom iso _

lemma map_glue (h : CatWords u v w) (p : B.Cuts S b.sys u)
    (q : B.Cuts S b.sys v) :
    b.map (b.glue w p q) = shed_merge h b.rep (b.map p) (b.map q) := by
  let G := genT b.C
  let a := (B.rep.tensIso (B.Addr S u) (B.Addr S v)).hom
  let m := (B.rep.gate (stack.merge
    (S.chassis.brocade B.rates Badge.chip (fun i => zoomMicro i.2) ⊤) h)).hom
  let g := (G.mul (b.cast (B.wire S u)) (b.cast (B.wire S v))).hom
  let f := (b.cast.mul (B.wire S u) (B.wire S v)).hom
  let pair := (b.map p).tensor (b.map q)
  have e : (B.lib S).mul u v w = a ≫ₐ m := B.rep.lib_mul _ h
  unfold glue map onto
  erw [e, b.showIn.app_map, b.showIn.app_rect, TFun.wireSys_rect]
  change (G.map (b.cast.map (a ≫ₐ m))).push ((g ≫ₐ G.map f).push pair) =
    (G.map (b.cast.map m)).push ((g ≫ₐ G.map (f ≫ₐ b.cast.map a)).push pair)
  rw [b.cast.map_seq, G.map_seq, G.map_seq]
  simp only [Mor.seq_push]

def rack (x : b.Lot l y) (w) (n : ℕ) : Set (B.Cuts S b.sys w) :=
  {p | b.map p ∈ b.rects x w n}

variable {b} {x : b.Lot l y} {n : ℕ}

lemma Visible.rect_of (s : b.Visible x) {u : Sigils} {p}
    (hp : p ∈ b.rects x u n) : ∃ q ∈ b.rack x u n, b.map q = p := by
  obtain ⟨t,ht,rfl⟩ := hp
  obtain ⟨q,e⟩ := s.seen u t
  exact ⟨q,⟨t,ht,e.symm⟩,e⟩

lemma Visible.split (s : b.Visible x) (h : CatWords u v w) {p}
    (hp : p ∈ b.rack x w n) :
    ∃ r ∈ b.rack x u n, ∃ t ∈ b.rack x v n, p = b.glue w r t := by
  obtain ⟨a,ha,e⟩ := hp
  have aux (u : Sigils) (hu : u ⊆ w) :
      ∃ q ∈ b.rack x u n, b.map q = x.rect u a := by
    apply s.rect_of
    have h' : u.forget.slots ⊆ w.forget.slots :=
      Finset.image_subset_image (Sigils.forget_mono hu)
    exact ⟨x.restrict h' a, s.allows_restrict h' a Finset.Subset.rfl (s.allows_mono ha hu le_rfl),
      s.rect_restrict h' a u Finset.Subset.rfl⟩
  obtain ⟨r,hr,er⟩ := aux u h.left
  obtain ⟨t,ht,et⟩ := aux v h.right
  refine ⟨_,hr,_,ht,b.showIn.injective ?_⟩
  change b.map p = b.map _
  rw [← e,b.map_glue h,er,et,s.rect_merge h]

end Bullet
end OAI.NumberTheory.Langlands.LatticeModifications.Place
