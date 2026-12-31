module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Drive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Avenue
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Climb
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BareFluent

@[expose] public section

/-!
# Height lemma

It suffices that any one positive step can be matched by a pair of rays
with total gain at least that deep at any pair of positive levels.
Afterwards we may narrow to any subchamber containing a translate.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tall

open PIT Supply Lab

variable {F : Face} {D ι : Type} [AddCommGroup D]
variable {h : Heading D ι} {ray ray' : Qty → ℚ → Prop} {yaw : ℚ → D}

lemma mono (t : Tall F h ray yaw) (k : ∀ u g, ray u g → ray' u g) :
    Tall F h ray' yaw := by
  intro P f s z
  obtain ⟨_,_,_,_,x,y,L⟩ := t P f s z
  exact ⟨_,_,_,_,k _ _ x,k _ _ y,L⟩

private lemma sup_n {x : Qty} (s : F.supports x) (n : ℕ) : F.supports (n • x) :=
  fun c hc => by simp [s c hc]

lemma of_double (v : h.Valid F)
    (k : ∀ y b, h.live y b → h.pos y b →
      ∃ u g d r, ray u g ∧ ray d r ∧ F.supports u ∧ F.supports d ∧
        ∀ n m : ℕ, 0 < n → 0 < m →
        ∀ z, h.cone.Pos (z + qr (h.label y b)) →
          h.cone.Pos (z + qr (h.label (n • u + m • d) (n • yaw g + m • yaw r)))) :
    Tall F h ray yaw := by
  intro P f s z
  let l (c : Qty × D) := qr (h.label c.1 c.2)
  obtain ⟨w,p,L⟩ := Upper.large h.cone _ ((f.image l).union (f.image (fun c => l c - z)))
  obtain ⟨y,b,S,rfl⟩ := v.surj w
  obtain ⟨u,g,d,r,U,R,a,c,K⟩ := k _ _ (v.live_of_pos S p) p
  refine ⟨u,g,d,r,U,R,fun x b e n m hn hm => ?_⟩
  dsimp only
  rw [add_assoc, add_assoc]
  constructor
  · apply v.live_of_pos ((s _ e).add ((sup_n a _).add (sup_n c _)))
    rw [Heading.pos,v.label_add,map_add]
    apply K n m hn hm
    simpa only [one_smul] using L _ (.inl ⟨_,e,rfl⟩) 1 Nat.one_pos
  · rw [v.label_add,map_add,add_sub_right_comm]
    apply K n m hn hm
    simpa only [one_smul] using L _ (.inr ⟨_,e,rfl⟩) 1 Nat.one_pos

lemma of_live (v : h.Valid F)
    (k : ∀ y b, h.live y b → ∃ g, ray y g ∧ yaw g = b) :
    Tall F h ray yaw := by
  refine of_double v (fun y b w p => ?_)
  obtain ⟨g,R,rfl⟩ := k y b w
  have s := (v.bright w).1.supports
  refine ⟨y,g,y,g,R,R,s,s,fun n m hn hm z l => ?_⟩
  rw [← add_nsmul,← add_nsmul]
  have a := Nat.add_pos_left hn m
  generalize n + m = t at a ⊢
  induction t, a using Nat.le_induction with
  | base => simpa using l
  | succ t _ ih =>
    rw [succ_nsmul,succ_nsmul,v.label_add,map_add,← add_assoc]
    exact h.cone.add ih p

lemma narrow (v : h.Valid F) (t : Tall F h ray yaw)
    {W : Qty → D → Prop} {u : Qty} {d : D} (s : F.supports u)
    (k : ∀ x b, h.live x b → W (u+x) (d+b)) :
    Tall F { h with live := W } ray yaw := by
  intro P f S z
  let sub (c : Qty × D) := (c.1-u,c.2-d)
  have S' : ∀ c ∈ sub '' P, F.supports c.1 := by
    rintro _ ⟨_,e,rfl⟩
    exact (S _ e).sub s
  obtain ⟨a,g,r,h',A,B,L⟩ := t _ (f.image sub) S' (z - qr (h.label u d))
  refine ⟨_,_,_,_,A,B,fun x b e n m hn hm => ?_⟩
  obtain ⟨w,p⟩ := L (x-u) (b-d) ⟨_,e,rfl⟩ n m hn hm
  dsimp only
  rw [show x = u + (x-u) by abel, show b = d + (b-d) by abel,
    add_assoc u,add_assoc u,add_assoc d,add_assoc d]
  refine ⟨k _ _ w,?_⟩
  change h.cone.Pos (qr (h.label _ _) - z)
  rw [v.label_add,map_add,add_comm,← sub_sub_eq_add_sub]
  exact p

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tall

/-!
# Reaching by dry rays

One pitch suffices in a single sector (also joint). On an avenue,
we can alternatively restrict to the rays in each lane.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Tide

/-- A sector is a nonempty upper region of the white orthant. -/
structure Sector (F : Face) (wide : Qty → Prop) : Prop where
  white {x} : wide x → F.White x
  add {x u} : wide x → F.supports u → 0 ≤ u → wide (x+u)
  start : ∃ x, wide x

variable {F G H : Face} {wide : Qty → Prop} {p : Bay F} {q : Bay G}

lemma sector (s : p.Sound) : Sector F p.Wide := by
  refine ⟨fun w => w.1,bay_add s,?_⟩
  obtain ⟨r,m⟩ := exists_rat_gt p.bound
  refine ⟨fun i => if i ∈ F then r else 0,
    bay_wide s (fun _ e => ite_eq_right e) (fun i => ?_) ?_⟩
  · exact ite_nonneg (Rat.cast_nonneg.mp (s.nonneg.trans m.le)) le_rfl
  · simpa [s.mem] using m

lemma Avenue.sector_joint (a : Avenue H wide p q) : Sector H wide := by
  obtain ⟨_,x⟩ := (sector a.run).start
  obtain ⟨_,y⟩ := (sector a.side).start
  exact ⟨a.white,a.add,⟨_,a.sum x y⟩⟩

abbrev dryRay (F : Face) (x : Qty) (b : ℚ) :=
  F.Sunray x ∧ b = 0

abbrev twoRay (F G : Face) (x : Qty) (b : ℚ) :=
  dryRay F x b ∨ dryRay G x b

lemma white_plus {x u : Qty} (h : F.White x) (s : F.supports u) (n : 0 ≤ u) :
    F.White (x+u) := by
  refine ⟨h.supports.add s,add_nonneg h.nonneg n,fun r m => ?_⟩
  obtain ⟨_,p⟩ := h.positive r m
  exact ⟨_, add_pos_of_pos_of_nonneg p (n _)⟩

lemma sun_white (ne : F.Nonempty) {x : Qty} (h : F.White x) : F.Sunray x := by
  obtain ⟨c,m⟩ := ne
  obtain ⟨k,pos⟩ := h.positive c.1 (Finset.mem_image_of_mem _ m)
  exact ⟨h.supports,h.nonneg,fun e => pos.ne' (congrFun e _)⟩

lemma dryTall (ne : F.Nonempty) : Tall F (bareHead F) (dryRay F) (fun _ => 0) :=
  Tall.of_live (Bare.heading F)
    fun _ _ w => ⟨0,⟨sun_white ne w,rfl⟩,Subsingleton.elim ..⟩

lemma Avenue.project_sun (a : Avenue H wide p q) {x : Qty} (w : H.White x) :
    F.Sunray (x.onSlots (lane p)) :=
  sun_white ⟨_,a.run.mem⟩ (by have g := Slots.white w (lane p); rwa [a.fx] at g)

private lemma grows {u : Qty} (nn : 0 ≤ u) {n : ℕ} (p : 0 < n) : u ≤ n • u :=
  (one_nsmul u).ge.trans (nsmul_le_nsmul_left nn p)

lemma Avenue.tall (a : Avenue H wide p q) :
    Tall H (bareHead H) (twoRay F G) (fun _ => 0) := by
  apply Tall.of_double (Bare.heading H)
  intro x b w _
  change H.White x at w
  have l := a.project_sun w
  have r := a.symm.project_sun w
  refine ⟨_,_,_,_,.inl ⟨l,rfl⟩,.inr ⟨r,rfl⟩,(l.supports.mono a.subset),
    (r.supports.mono a.symm.subset),?_⟩
  intro n m hn hm z pos i
  have le := (a.recombine w.supports).ge.trans
    (add_le_add (grows l.nonneg hn) (grows r.nonneg hm))
  exact (pos i).trans_le (by
    change z i + (x i : ℝ) ≤ z i + _
    gcongr
    exact Rat.cast_le.mpr (le i))

lemma Sector.tall {ray} (s : Sector F wide)
    (t : Tall F (bareHead F) ray (fun _ => 0)) {W : Qty → Idle → Prop}
    (k : ∀ {x b}, wide x → W x b) :
    Tall F { bareHead F with live := W } ray (fun _ => 0) := by
  obtain ⟨x,w⟩ := s.start
  refine t.narrow (Bare.heading F) (d := 0) (s.white w).supports ?_
  intro y b l
  change F.White y at l
  exact k (s.add w l.supports l.nonneg)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
