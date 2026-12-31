module

public import OAI.Probability.Langlands.Amal.Aim
public import OAI.NumberTheory.Langlands.MorMetric
public import OAI.NumberTheory.Langlands.RankAPI
import OAI.NumberTheory.Langlands.AcBasic
import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Transfer of Aim projectors under agreement of all tests
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Filter
open scoped Topology

variable {A B C D : Ac.{0}} [Abel A] [Measured A] [Abel B] [Measured B]
variable {ι : Type} {l : Filter ι}

theorem Aim.comp {X : A} {a : ι → Mor X X} {p} (h : Aim l a p)
    {J : Type} {k : Filter J} {f} (hf : Tendsto f k l) :
    Aim k (fun i => a (f i)) p :=
  ⟨h.idem,h.range.comp hf,h.ker.comp hf,fun _ => h.comm _⟩

theorem Aim.both {X : A} {a : ι → Mor X X} {p} [l.NeBot] (h : Aim l a p)
    (c : ∀ i j, a i ≫ₐ a j = a j ≫ₐ a i) :
    Tendsto (fun z => (len A).rk (a z.1 ≫ₐ a z.2)) (l ×ˢ l) (𝓝 ((len A).rk p)) := by
  rw [← h.idem]
  exact ((h.comp tendsto_fst).seq (h.comp tendsto_snd) (fun _ _ => c ..)).rank

structure Coupling (F : AF C A) (G : AF C B) (X : C) where
  rel : Mor (F X) (F X) → Mor (G X) (G X) → Prop
  sub {x y x' y'} : rel x x' → rel y y' → rel (x-y) (x'-y')
  seq {x y x' y'} : rel x x' → rel y y' → rel (x ≫ₐ y) (x' ≫ₐ y')
  rk {x y} : rel x y → (len A).rk x = (len B).rk y
  closed : IsClosed {z | rel (Prod.fst z) (Prod.snd z)}
  maps (x : Mor X X) : rel (F.map x) (G.map x)
  aim {ι : Type} {l : Filter ι} [l.NeBot] (x : ι → Mor X X)
    (c : ∀ i j, x i ≫ₐ x j = x j ≫ₐ x i) {p q} :
    Aim l (F.map ∘ x) p → Aim l (G.map ∘ x) q → rel p q

namespace Coupling

variable [Abel D] [Measured D]

structure Leg (U : AF C D) (F : AF C A) where
  V : AF D A
  measured : V.Scales 1
  e : AI (U.seq V) F

namespace Leg
variable {U : AF C D} {F : AF C A} (m : Leg U F) {X Y : C}

def map (x : Mor (U X) (U Y)) : Mor (F X) (F Y) :=
  (m.e.app X).inv ≫ₐ m.V.map x ≫ₐ (m.e.app Y).hom

theorem maps (x : Mor X Y) : m.map (U.map x) = F.map x := by
  unfold map
  change _ ≫ₐ (U.seq _).map x ≫ₐ _ = _
  rw [m.e.natural,IsoA.inv_hom_seq]

theorem sub (x y : Mor (U X) (U Y)) : m.map (x-y) = m.map x - m.map y := by
  simp [map,Mor.sub_seq,Mor.seq_sub]

theorem seq (x y : Mor (U X) (U X)) : m.map (x ≫ₐ y) = m.map x ≫ₐ m.map y := by
  simp [map,AF.map_seq]

theorem rk (x : Mor (U X) (U Y)) : (len A).rk (m.map x) = (len D).rk x := by
  rw [map,(len A).rk_epic_seq (m.e.app _).inv_epic,
    (len A).rk_seq_monic _ (m.e.app _).hom_monic,m.measured.rk_eq]

theorem dist_eq (x y : Mor (U X) (U Y)) : dist (m.map x) (m.map y) = dist x y := by
  rw [Mor.dist_eq,← sub,rk]; rfl

theorem aim {x : ι → Mor X X} {r} (h : Aim l (U.map ∘ x) r) :
    Aim l (F.map ∘ x) (m.map r) := by
  simpa only [Function.comp_def,maps] using h.map m.map m.seq 1 (by simp [rk])

include m in
theorem lift [LengthComplete D] [l.NeBot] {x : ι → Mor X X}
    (c : ∀ i j, x i ≫ₐ x j = x j ≫ₐ x i) {p} (h : Aim l (F.map ∘ x) p) :
    ∃ r, Aim l (U.map ∘ x) r := by
  refine Aim.exists_aim (fun i j => by
    simp only [Function.comp_apply,← U.map_seq]; rw [c]) (s := (len A).rk p) ?_ ?_
  · simp only [Function.comp_def,← m.rk,maps]
    exact h.rank
  · simp only [Function.comp_def,← m.rk,m.seq,maps]
    exact h.both (fun i j => by simp only [Function.comp_apply,← F.map_seq]; rw [c])

end Leg

theorem of_legs [LengthComplete D] {U : AF C D} {F : AF C A} {G : AF C B}
    (m : Leg U F) (n : Leg U G) (X : C) : Nonempty (Coupling F G X) := by
  refine ⟨fun x y => ∃ z, m.map z = x ∧ n.map z = y, ?_,?_,?_,?_,
    fun x => ⟨_,m.maps x,n.maps x⟩,?_⟩
  · rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
    exact ⟨_,m.sub x y,n.sub x y⟩
  · rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
    exact ⟨_,m.seq x y,n.seq x y⟩
  · rintro _ _ ⟨x,rfl,rfl⟩
    rw [m.rk,n.rk]
  · have e : Isometry (fun x : Mor (U X) (U X) => (m.map x,n.map x)) :=
      Isometry.of_dist_eq (by simp [Prod.dist_eq,m.dist_eq,n.dist_eq])
    have hr : {z | ∃ x : Mor (U X) (U X), m.map x = Prod.fst z ∧ n.map x = Prod.snd z}
        = Set.range (fun x => (m.map x,n.map x)) := Set.ext (by rintro ⟨_,_⟩; simp)
    rw [hr]
    exact e.isClosedEmbedding.isClosed_range
  · intro ι l _ x c p q hp hq
    obtain ⟨z,h⟩ := m.lift c hp
    exact ⟨z,(m.aim h).unique hp,(n.aim h).unique hq⟩

theorem exists_of [RankGenerationAPI] [LengthComplete A] [LengthComplete B]
    (F : AF C A) (G : AF C B)
    (h : ∀ {X Y : C} (a : Mor X Y), (len A).rk (F.map a) = (len B).rk (G.map a))
    (X : C) : Nonempty (Coupling F G X) := by
  obtain ⟨D,a,b,c,U,V,g,v,⟨i⟩⟩ := RankGenerationAPI.factor F
  let m : Leg U F := ⟨V,v,i⟩
  obtain ⟨W,w,⟨j⟩⟩ := g.lift_one G (fun _ _ _ => by rw [← m.rk,m.maps,h])
  exact of_legs m ⟨W,w,j⟩ X

end Coupling

end OAI.Probability.Langlands.Amal
