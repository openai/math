module

public import OAI.NumberTheory.Langlands.Price.RelationDef
import OAI.NumberTheory.Langlands.Cuts.Trunc
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Closed threshold for a pairing bound
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits Filter Topology

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {d d' : ℝ}

universe u

section
variable {A : Type u} [Category* A] [Preadditive A] {F : C ⥤ A} {G : D ⥤ A}

lemma PairBound.mono (h : P.PairBound Q F G d) (e : d ≤ d') : P.PairBound Q F G d' :=
  fun _ _ _ x y => h x (Q.low_mono y (sub_le_sub_left e _))

end

lemma sendsHigh_iff_pairBound (F : C ⥤ D) :
    P.SendsHigh Q F d ↔ P.PairBound Q F (𝟭 D) d :=
  ⟨fun h _ _ _ x y => Q.orth (h x) y,
    fun h _ _ x => Q.high_of_orth (fun _ y => h x y)⟩

lemma sendsLow_iff_pairBound (G : D ⥤ C) :
    Q.SendsLow P G d ↔ P.PairBound Q (𝟭 C) G d :=
  ⟨fun h _ _ _ x y => P.orth x (by simpa using h y),
    fun h _ _ y => P.low_of_orth (fun _ x => h x (by simpa))⟩

variable {A : TriCat.{u}} {F : C ⥤ A} {G : D ⥤ A}

/-- Vanishing against the closed low aisle at an endpoint threshold.
The gap-vanishing hypothesis gives a uniquely compatible family of
factorizations through shrinking lower parts. -/
lemma PairNull.bound (h : P.PairNull Q F G)
    (r : P.Regular) (e : TriCat.Exact F)
    (b : ∀ d' > d, P.PairBound Q F G d') :
    P.PairBound Q F G d := by
  intro p X Y x y f
  obtain ⟨u,anti,gt,t⟩ := exists_seq_strictAnti_tendsto p
  have vanish n {Z} (z : P.High (u n) Z) (g : F.obj Z ⟶ G.obj Y) : g = 0 :=
    b (d + (u n-p)) (by linarith [gt n]) z (Q.low_mono y (by linarith)) g
  choose g eq using fun n =>
    (e (P.cut_tri (u n) X)).desc (vanish n (P.upper_high ..) (F.map (P.inc ..) ≫ f))
  let v (n : ℕ) :=
    P.descProj (u n) (P.low_mono (P.lower_low (u (n+1)) X)
      (anti.antitone (Nat.le_succ n))) (P.proj _ X)
  have bound : P.Bounded (fun n => P.lower (u n) X) :=
    ⟨p, u 0, fun n => ⟨(P.cut _ _).high_B x,
      P.low_mono (P.lower_low ..) (anti.antitone (Nat.zero_le n))⟩⟩
  have u0 := r X p
  rw [ContinuousWithinAt, P.mass_of_isZero (P.lower_zero x)] at u0
  have inj := (h.left v Y bound (u0.comp
    (tendsto_nhdsWithin_iff.mpr ⟨t, .of_forall fun n => (gt n).le⟩))).injective
  have zg : g = fun _ => 0 := by
    apply inj
    funext n
    dsimp only
    rw [comp_zero, sub_self, sub_eq_zero]
    obtain ⟨_,s⟩ := C.exists_susp (P.upper (u n) X)
    obtain ⟨_,k⟩ := (P.cut_tri _ _).rot s
    apply (e k).desc_ext (vanish n (P.high_shift s (P.upper_high ..) (by linarith)))
    rw [eq, ← Category.assoc, ← F.map_comp]
    simp only [v, P.proj_descProj, eq]
  rw [← eq 0, zg]
  exact comp_zero

lemma PairNull.bound_lim (h : P.PairNull Q F G) (r : P.Regular) (e : TriCat.Exact F)
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℝ}
    (t : Tendsto u l (𝓝 d)) (b : ∀ᶠ i in l, P.PairBound Q F G (u i)) :
    P.PairBound Q F G d := by
  apply h.bound r e
  intro c dc
  obtain ⟨_,b,le⟩ := (b.and (t.eventually_le_const dc)).exists
  exact b.mono le

end OAI.NumberTheory.Langlands.Price
