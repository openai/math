module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Steam
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Verdancy near parameter zero
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch

open _root_.CategoryTheory AG Space Wall

variable {R : Roster} {S : Shape R} {A B : R.Alg} {O : Layer S} {b : Branch R.toGround}

section
variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {t : Parameter G}

private lemma verdant_patches {h : VHeight t} (reg : h.Regular)
    (loc : ∀ x, ∃ (U : Space k) (i : U ⟶ X), OpenImm i ∧
      x ∈ Set.range (ptMap i) ∧ (h.over i).Verdant) :
    h.Verdant where
  regular := reg
  loc x := by
    obtain ⟨U,i,hi,⟨y,rfl⟩,v⟩ := loc x
    obtain ⟨V,j,hj,⟨z,rfl⟩,l⟩ := v.loc y
    exact ⟨V,j ≫ i,hj.comp hi.etale,⟨z,ptMap_comp ..⟩,l⟩

private lemma verdant_extend {h : VHeight t} (reg : h.Regular)
    (zero : ∀ {V : Space k} (j : V ⟶ X), VHeight.Verdant (0 : VHeight (t.over j)))
    {U : Space k} {i : U ⟶ X} (hi : OpenImm i) (v : (h.over i).Verdant)
    (cover : ∀ {A} (x : X A) (p : PrimeSpectrum A), t.val x ∈ p.asIdeal →
      point x p ∈ Set.range (ptMap i)) :
    h.Verdant := by
  apply verdant_patches reg
  rintro ⟨A,x,p⟩
  by_cases hp : t.val x ∈ p.asIdeal
  · exact ⟨_,_,hi,cover x p hp,v⟩
  let W : Set X.Pt := Pt.lift (fun x p => t.val x ∉ p.asIdeal) (by
    intro _ _ φ x p
    rw [← t.map]; rfl)
  have op : IsOpen W := fun _ y => (PrimeSpectrum.basicOpen (t.val y)).isOpen
  have eq : h.over (X.onSet W).ι = 0 := by
    funext C y
    exact reg.unit y.val.val y.2 (isUnit_iff_primes.mpr y.val.2)
  exact ⟨_,_,openImm_onSet op, by rw [range_ptMap_onSet]; exact hp, by rw [eq]; exact zero _⟩

end

namespace Trickle

variable {T : Trait S} (d : Trickle b O) {h : VHeight (O.param T)}

private lemma point_enter (b : Branch R.toGround) (T : Trait S)
    (x : O.space A) (p : PrimeSpectrum A) (hx : (now b O T).val x ∈ p.asIdeal) :
    point x p ∈ Set.range (ptMap (b.enter O.t)) := by
  let s := Polynomial.aeval ((now b O T).val x) b.u
  obtain ⟨q,hq⟩ := exists_primeMap_toAway (s:=s) (b.u_not_mem hx)
  have hc : b.Clear (O.t.app (O.space.map (toAway s) x)) := by
    rw [O.t.naturality, Clear, drop_map, Polynomial.aeval_algHom_apply]
    exact isUnit_toAway _
  refine ⟨point ⟨_,hc⟩ q, ?_⟩
  change point (O.space.map _ _) q = _
  rw [point_map,hq]

lemma green_of (reg : h.Regular)
    (zero : ∀ {V : Space R.k} (j : V ⟶ O.space),
      VHeight.Verdant (0 : VHeight ((now b O T).over j)))
    (v : (VHeight.pull (d.away T) h).Verdant) :
    (d.steam h).Verdant :=
  verdant_extend (d.steam_regular h reg) zero (b.open_enter _) (by rwa [steam_enter])
    (point_enter b T)

end Trickle
end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch
