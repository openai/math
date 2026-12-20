module

public import OAI.NumberTheory.RankCircuits.XL.Patch.Wash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

namespace Still.Bead

open Wash

abbrev Index := Bool × Fin 2 × Fin 2

def tone : Tone Index (Option Bool) where
  val _ := 1
  pos _ := by decide
  color
    | (a,_,_), some b => if a = b then 1 else 0
    | (_,i,j), none => (([i,j].count 1 : ℕ) : ℤ)

abbrev Word := Line Index

def tag (x : Option Index) := x.map Prod.fst
def tags (l : Word) := l.map tag

def ends : Option Index → List (Fin 2)
  | none => []
  | some (_,i,j) => [i,j]
def bits (l : Word) := l.flatMap ends

lemma tail_tag (l : Word) (a : Bool) :
    tone.tail l (some a) = (tags l).count (some a) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Tone.tail_cons, Pi.add_apply, ih, add_comm]
    rcases x with _|⟨b,i,j⟩
    · simp [tags, tag]
    · simp [tags, tag, tone, List.count_cons]

lemma tail_bits (l : Word) : tone.tail l none = (bits l).count 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Tone.tail_cons, Pi.add_apply, ih]
    change _ = ((ends x ++ bits l).count 1 : ℤ)
    rw [List.count_append, Nat.cast_add]
    cases x <;> rfl

lemma mass (l : Word) :
    tone.mass l = (tags l).count (some false) + (tags l).count (some true) +
      6 * (tags l).count none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Weight.mass_cons, ih, show tags (x::l) = tag x :: tags l by rfl]
    rcases x with _|⟨_|_,i,j⟩ <;> simp [tone, tag, List.count_cons] <;> omega

lemma length (l : Word) :
    (bits l).length = 2 * ((tags l).count (some false) + (tags l).count (some true)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show bits (x::l) = ends x ++ bits l by rfl, List.length_append, ih,
        show tags (x::l) = tag x :: tags l by rfl]
    rcases x with _|⟨_|_,i,j⟩ <;> simp [ends, tag] <;> omega

lemma counts {l m : Word} (h : tone.tail l = tone.tail m) (a : Bool) :
    (tags l).count (some a) = (tags m).count (some a) := by
  simpa only [tail_tag, Nat.cast_inj] using congrFun h (some a)

lemma clear : tone.Clear := by
  intro l m hl hm h
  have c (k : Word) (hk : none ∉ k) : (tags k).count none = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp [tags, tag, hk]
  rw [mass, mass, counts h, counts h true, c l hl, c m hm]

lemma tags_perm {l m : Word} (h : tone.tail l = tone.tail m) (hm : tone.mass l = tone.mass m) :
    (tags l).Perm (tags m) := by
  rw [List.perm_iff_count]
  rintro (_|a)
  · rw [mass, mass, counts h, counts h true] at hm
    omega
  · exact counts h a

lemma bits_perm {l m : Word} (h : tone.tail l = tone.tail m) :
    (bits l).Perm (bits m) := by
  have len : (bits l).length = (bits m).length := by rw [length, length, counts h, counts h true]
  have ones : (bits l).count 1 = (bits m).count 1 := by
    simpa only [tail_bits, Nat.cast_inj] using congrFun h none
  have sum (k : List (Fin 2)) : k.length = k.count 0 + k.count 1 := by
    induction k with
    | nil => rfl
    | cons x k ih =>
      rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;>
        simp [ih] <;> omega
  rw [sum, sum, ones] at len
  rw [List.perm_iff_count]
  intro x
  rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;> omega

variable (p : Nat.Primes) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
  (f : Index → A)

/-- Moves on variable pairs. -/
structure Moves : Prop where
  turn (a i j) : Dye p tone.toWeight f [some (a,i,j)] [some (a,j,i)]
  swap (a b i j r s) : Dye p tone.toWeight f
    [some (a,i,j), some (b,r,s)] [some (a,r,j), some (b,i,s)]

structure Link (l m : Word) : Prop where
  tags_perm : (tags l).Perm (tags m)
  bits_perm : (bits l).Perm (bits m)
  dye : Dye p tone.toWeight f l m

variable {p f} {l m k : Word}

lemma Link.trans (h : Link p f l m) (g : Link p f m k) : Link p f l k :=
  ⟨h.tags_perm.trans g.tags_perm, h.bits_perm.trans g.bits_perm, h.dye.trans g.dye⟩

lemma Link.perm (h : l.Perm m) : Link p f l m :=
  ⟨h.map _, h.flatMap_right _, .perm h⟩

lemma Link.cons (h : Link p f l m) (x) : Link p f (x::l) (x::m) :=
  ⟨h.tags_perm.cons _, h.bits_perm.append_left _, h.dye.cons _⟩

namespace Moves
variable (h : Moves p f)
include h

lemma tilt (a i j l) : Link p f (some (a,i,j)::l) (some (a,j,i)::l) :=
  ⟨.refl _, List.Perm.swap j i _, (h.turn ..).append_right _⟩

lemma cross (a b i j r s l) : Link p f
    (some (a,i,j) :: some (b,r,s) :: l)
    (some (a,r,j) :: some (b,i,s) :: l) :=
  ⟨.refl _,
   (List.Perm.swap j i _).trans
     (((List.Perm.swap r i _).cons j).trans (List.Perm.swap r j _)),
   (h.swap ..).append_right _⟩

lemma pull {x} (hx : x ∈ bits l) :
    ∃ a j m, Link p f l (some (a,x,j)::m) := by
  obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
  have perm : Link p f l (y::_) := Link.perm (List.perm_cons_erase hy)
  rcases y with _|⟨a,i,j⟩
  · cases hx
  · simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨_,_,_,perm⟩
    · exact ⟨_,_,_,perm.trans (h.tilt ..)⟩

lemma row (a i j) {x} (hx : x ∈ i :: bits l) :
    ∃ m, Link p f (some (a,i,j)::l) (some (a,x,j)::m) := by
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ⟨_, .perm (.refl _)⟩
  · obtain ⟨b,s,k,g⟩ := h.pull hx
    exact ⟨_, (g.cons _).trans (h.cross ..)⟩

lemma fill (a i j) {x y}
    (hb : (i :: j :: bits l).Perm (x :: y :: bits k)) :
    ∃ m, Link p f (some (a,i,j)::l) (some (a,x,y)::m) := by
  obtain ⟨s,n,g⟩ : ∃ s n, Link p f (some (a,i,j)::l) (some (a,x,s)::n) := by
    by_cases e : x = j
    · subst x; exact ⟨_, _, h.tilt ..⟩
    have hx := hb.mem_iff.mpr (List.mem_cons_self (a := x))
    simp only [List.mem_cons, e, false_or] at hx
    exact ⟨_, h.row a i j (List.mem_cons.mpr hx)⟩
  have hb' : (x :: s :: bits n).Perm (x :: y :: bits k) := g.bits_perm.symm.trans hb
  obtain ⟨m,t⟩ := h.row a s x (hb'.cons_inv.mem_iff.mpr List.mem_cons_self)
  exact ⟨_, ((g.trans (h.tilt ..)).trans t).trans (h.tilt ..)⟩

lemma front (x) (ht : (tags m).Perm (tags (x :: k)))
    (hb : (bits m).Perm (bits (x :: k))) :
    ∃ n, Link p f m (x::n) := by
  obtain ⟨y,hy,e⟩ := List.mem_map.mp (ht.mem_iff.mpr (show tag x ∈ _ from List.mem_cons_self))
  have perm : Link p f m (y::_) := Link.perm (List.perm_cons_erase hy)
  rcases x with _|⟨a,u,v⟩ <;> rcases y with _|⟨b,i,j⟩ <;> cases e
  · exact ⟨_, perm⟩
  · obtain ⟨_,g⟩ := h.fill _ i j (perm.bits_perm.symm.trans hb)
    exact ⟨_,perm.trans g⟩

lemma dye (ht : (tags l).Perm (tags m)) (hb : (bits l).Perm (bits m)) :
    Dye p tone.toWeight f l m := by
  induction m generalizing l with
  | nil =>
    have hl : l = [] := by simpa [tags] using ht.length_eq
    exact hl ▸ Dye.refl _
  | cons x k ih =>
    obtain ⟨n,g⟩ := h.front x ht hb
    have ht' : (tag x :: tags n).Perm (tag x :: tags k) := g.tags_perm.symm.trans ht
    have hb' : (ends x ++ bits n).Perm (ends x ++ bits k) := g.bits_perm.symm.trans hb
    exact g.dye.trans ((ih ht'.cons_inv ((List.perm_append_left_iff _).mp hb')).cons _)

theorem ties : Ties p tone f :=
  fun _ _ hm ht => h.dye (tags_perm ht hm) (bits_perm ht)

end Moves

end Still.Bead

end OAI.NumberTheory.RankCircuits.XL.Gal
