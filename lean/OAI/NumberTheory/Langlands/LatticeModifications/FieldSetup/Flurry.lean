module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.PieWeather
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Frost
import OAI.NumberTheory.Langlands.LatticeModifications.ShelfTrace

/-!
# Light weather through the final vertex

Controlled denominators on a unary pair when the final lattice
agrees sufficiently far with one of a finite family.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Filter _root_.Topology Scope Scope.Quake MGL

variable {F : Type} [Field F] [NumberField F]

abbrev Lat0 (S : FieldSetup F) (p : Nat.Primes) :=
  Coset S.n S.Emb (AinfC p) (FrameC p)

variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}

def Scope.Quake.Pair.lat0 (x : q.Pair) : S.Lat0 p :=
  (x.string false).lat (Fin.last _)

lemma Scope.Quake.Pair.lat0_symm (x : q.Pair) (s : Bool) :
    (x.string s).lat (Fin.last _) = x.lat0 := by
  cases s
  · rfl
  symm
  apply x.compat.2
  simp

  have e (b) : (q.profile b).word.length = (q.shape.order b).length :=
    List.length_map ..
  rw [e,e,List.take_length,List.take_length]
  apply (List.perm_ext_iff_of_nodup (q.shape.nodup _) (q.shape.nodup _)).mpr
  simp [q.shape.mem]

namespace Flurry

/-- Enough clearance through any probe depth t≤t₀ when matching
the last lattice of any center. -/
def Forecast (l : S.Scope p) (a : S.QuakeShape)
    (A : Set (S.Lat0 p)) (n : ℕ) (t₀ : ℝ) : Prop :=
  ∀ y ∈ A, ∀ t ≤ t₀, ∀ s (X : l.Plate a s),
    Coset.Close (Fr.ideal p t) y (X.lat (Fin.last _)) → X.Clear n t

private lemma one (l : S.Scope p) (a : S.QuakeShape) (y : S.Lat0 p) :
    ∃ n, ∃ t₀ > 0, Forecast l a {y} n t₀ := by
  obtain ⟨r,rfl⟩ := Coset.mk_surjective y
  let P : l.Plate a false := ⟨1,1,fun _ => r,1⟩
  obtain ⟨n,t₀,hp,hc⟩ := P.exists_thick
  refine ⟨n,t₀,hp,?_⟩
  rintro _ rfl t ht s X h
  exact Plate.clear_iff.mpr fun e =>
    (Plate.clear_iff.mp (hc.mono_depth ht) e).both (Coset.Close.mate h e) (.refl 1)

lemma forecast (l : S.Scope p) (a : S.QuakeShape) {A : Set (S.Lat0 p)} (h : A.Finite) :
    ∃ n, ∃ t₀ > 0, Forecast l a A n t₀ := by
  induction A, h using Set.Finite.induction_on with
  | empty => exact ⟨0,1,one_pos,fun _ => False.elim⟩
  | @insert y A _ _ ih =>
    obtain ⟨n,t,ht,h⟩ := one l a y
    obtain ⟨m,d,hd,k⟩ := ih
    refine ⟨max n m,min t d,lt_min ht hd,?_⟩
    rintro x (rfl | hx) e he s X hX
    · exact (h _ rfl _ (le_min_iff.mp he).1 s X hX).mono (le_max_left ..)
    · exact (k _ hx _ (le_min_iff.mp he).2 s X hX).mono (le_max_right ..)


open Rates

lemma Forecast.weather {A : Set (S.Lat0 p)} {t₀ s u : ℝ}
    {F₀ : S.Metar} (h : Forecast l q.shape A F₀.denom t₀)
    (tag : TagSynch (pot s 0.020 * u) q.tag (fun _ => Tag.residual p _))
    {x : q.Pair} (roof : x.label ∈ S.roof F₀.level (pot s 0.030))
    (le : u / cap s ≤ t₀)
    {y} (hy : y ∈ A)
    (hc : Coset.Close (Fr.ideal p (u / cap s)) y x.lat0)
    (b : Bool) :
    (x.site b).plate.Weather F₀ s u where
  realized := (x.site b).realized
  height := by simpa [Site.plate, Site.toAuto_base] using! roof
  shallow i := by
    have hi := tag i
    rw [← Tags.comap_depth, Ideal.mem_comap,map_sub] at hi
    change (q.tag i).z.val - _ ∈ _
    simp only [Tag.z_val]
    simp at hi
    exact hi
  clear := h _ hy _ le _ _ (by
    rw [Plate.lat,Site.plate,(q.presents_plate ..).vertex]
    rw [← x.lat0_symm b] at hc
    exact hc)

end Flurry
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

