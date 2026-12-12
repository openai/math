module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Coordinates
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Homotopy

/-! Torus additivity and realization of crossed factors on DA probes. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open DAgm Cell Global

variable {k : Type} [Field k] (S : System k) (A : Cell (SmFT k))
local notation "q" => Functor.obj (Q k)

namespace System

variable {X Y : SmFT k} {V W : RingSpace}
variable (t : Rep X V) (r : Rep Y W) (s : ℤ)

def space :
    (q A ⟶ q (Slice X s)) ≃+ (S.probe A).rings.M V (-s) 0 :=
  (S.rep A _).trans (AddEquiv.ofBijective ((S.probe A).map (send t s) 0)
    (weq t s (S.probe A) 0))

lemma cube_nat (f : X ⟶ Y) (g : V ⟶ W)
    (e : g.app _ t.generic = W.map (sections f) r.generic) (x) :
    S.space A r s (x ≫ (Q k).map (Slice.map f s)) =
      (S.probe A).rings.push g (-s) 0 (S.space A t s x) := by
  change (S.probe A).map _ _ (S.rep _ _ _) = _
  rw [rep_post, ← Probe.map_comp_apply, natural t r s f g e, Probe.map_comp_apply]
  rfl

lemma space_map (f : X ⟶ Y) (g : V ⟶ W)
    (e : g.app _ t.generic = W.map (sections f) r.generic) :
    S.space (Slice X s) r s ((Q k).map (Slice.map f s)) =
      (S.probe _).rings.push g (-s) 0 (S.space _ t s (𝟙 _)) := by
  simpa only [Category.id_comp] using S.cube_nat (Slice X s) t r s f g e (𝟙 _)

open Space AlgebraicGeometry

lemma unshift (s : ℤ) {X Y : SmFT k} {f g h j : X ⟶ Y}
    (w : (Q k).map (Slice.map f s) =
      (Q k).map (Slice.map g s) + (Q k).map (Slice.map h s) - (Q k).map (Slice.map j s)) :
    (Q k).map (singleMap f) =
      (Q k).map (singleMap g) + (Q k).map (singleMap h) - (Q k).map (singleMap j) := by
  apply (shiftFunctor _ s).map_injective
  simp only [Functor.map_sub,Functor.map_add,shift_Q_map]
  exact w

include S in
theorem torus_add [CharZero k] :
    (Q k).map (singleMap (SmFT.torusMul k)) =
      (Q k).map (singleMap (SmFT.fst _ _)) + (Q k).map (singleMap (SmFT.snd _ _)) -
      (Q k).map (singleMap (SmFT.toBase _ ≫ SmFT.torusPt 1)) := by
  let s : ℤ := 0
  let u := repUnit k
  let p := repProd u u
  apply unshift s
  apply (S.space _ u s).injective
  rw [map_sub,map_add,
    S.space_map p u s (SmFT.torusMul k) (torus.mul (p1 _ _) (p2 _ _)) SmFT.torusMul_coord.symm,
    S.space_map p u _ (SmFT.fst _ _) (p1 _ _) rfl,
    S.space_map p u _ (SmFT.snd _ _) (p2 _ _) rfl,
    S.space_map p u s (_ ≫ _) (torus.one _) _, (S.geometric _).torus_mul]
  · rfl
  · symm
    change unitMap (SmFT.toBase ((Plus.G k).prod (Plus.G k)) ≫ SmFT.torusPt 1) (Gm.coord k) = 1
    rw [unitMap_comp,unitMap.eq_def (SmFT.torusPt _),SmFT.torusPt_base,Gm.sectionOf_coord,map_one,map_one]

open Box
variable {A}

lemma crossed_space {n} (x : q A ⟶ q (J k n)) :
    S.space A (Box.rep k n) n x ∈ Cube.crossed (S.probe A).rings n 0 ↔
      ∀ i, x ≫ (Q k).map (reset k i) = 0 := by
  rw [Cube.mem_crossed]
  refine forall_congr' fun i => ?_
  rw [← S.cube_nat A _ _ _ _ _ (compatible_reset k i), map_eq_zero_iff _ (AddEquiv.injective _)]

def cross (A) (n) :
    (q A ⟶ q (Tpow k n)) →+ Cube.crossed (S.probe A).rings n 0 :=
  AddMonoidHom.mk' (fun x => ⟨S.space A (Box.rep k n) n (x ≫ (Q k).map (back k n)),
    (S.crossed_space _).mpr (fun i => by rw [Category.assoc,back_reset,Limits.comp_zero])⟩)
    (fun _ _ => Subtype.ext <| (congrArg _ (Preadditive.add_comp ..)).trans (map_add _ _ _))

lemma cross_bij (A n) : Function.Bijective (S.cross A n) := by
  constructor
  · intro x y h
    have e := (S.space _ (Box.rep k n) n).injective (congrArg Subtype.val h)
    replace e := congrArg (· ≫ (Q k).map (Box.proj k n)) e
    simpa only [Category.assoc,back_proj,Category.comp_id] using e
  · rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := (S.space A (Box.rep k n) n).surjective z
    have h := (S.crossed_space x).mp hz
    refine ⟨x ≫ (Q k).map (Box.proj k n),Subtype.ext (congrArg (S.space A _ _) ?_)⟩
    rw [Category.assoc,← Functor.map_comp]
    refine project_induction k n (fun p => x ≫ (Q k).map p = x) (by simp)
      (fun _ _ e d => by rw [Functor.map_comp, ← Category.assoc,e,d]) ?_
    intro i
    rw [Functor.map_sub,(Q k).map_id,Preadditive.comp_sub,h]; simp

end System
end OAI.NumberTheory.Transcendence.MixedTate.DAK
