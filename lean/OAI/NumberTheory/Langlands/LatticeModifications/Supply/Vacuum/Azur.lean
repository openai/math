module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Road
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Couple

/-!
# Upper bound via completions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


variable {T : Tray} {F : Face} {Z : Badges}

namespace Vessel
variable {R : ℝ} {v : Vessel T F R}

lemma Panel.fits (h : v.Panel Z) : (Vacuum.raised Z v.d).Fits T.badges :=
  ⟨h.raised.sub,v.fits.grains, fun y =>
    disjoint_union_left.mpr ⟨h.grains _ y,v.fits.apart y⟩⟩

namespace Halo
variable {n} {j : Fin n → Badges} (g : v.Halo Z j)
include g

lemma nonempty (i) : (j i).Nonempty := by
  by_contra! h
  simpa [Badges.slots,h] using (g.unary i).slots

lemma injective : Function.Injective j := by
  intro i k e
  by_contra n
  obtain ⟨_,m⟩ := g.nonempty i
  exact disjoint_left.mp (g.pairs n) m (by rwa [←e])

lemma liftable : Liftable T.badges Z (univ.image j) v.d := by
  refine ⟨g.toBase.panel.fits,g.disj,image_subset_iff.mpr fun i _ =>
    mem_powerset.mpr (g.low i).valid,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro _ m z
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    obtain ⟨_,m⟩ := g.nonempty i
    exact disjoint_left.mp ((g.view_j i).grains _ z) m m
  · exact forall_mem_image.mpr fun i _ => g.disjoint i
  · exact forall_mem_image.mpr fun i _ => (g.view_j i).grains

end Halo
end Vessel

namespace Road
variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
variable {P : Settings} (d : Road U N P T F) {v : Vessel T F P.R}

def free (a : Cell Badge) (i) := null (d.w i) (d.c i) a

def extra (v : Vessel T F P.R) (Z) (i) := d.free (raised Z v.d) i - d.rank Z i

lemma ray_gain (h : v.Panel Z) {m} (e : width Z = ray v.L m) (n : 0 ≤ m) (b : m ≤ v.height) :
    Tab U (d.wage v.x) (d.extra v Z) (P.ε v.pad) := by
  let a := v.a - v.d.G.card * v.h
  have e' : Tab U (d.wage v.x) (d.free (raised Z v.d))
      (d.σ v.s (ray v.L m + ray v.L a)) := by
    rw [←ray_add]
    unfold a
    rw [← add_sub_assoc]
    exact Tab.of_norm (d.wage_eq h.raised) (d.oracle.core.fee (h.fee e n))
  refine (e'.sub (d.unary h.hit)).mono ?_
  rw [e]
  exact (d.precise v).small (ray_nonneg n) (ray_le b v.height_pos.le)
    (ray_nonneg ((bonus_pos ..).le.trans v.lower))
    (ray_le v.upper (mul_nonneg (Nat.cast_nonneg _) (bonus_pos ..).le))

variable {j : Fin P.t.size → Badges}

lemma square (g : v.Halo Z j) :
    Tab U (d.wage v.x) (fun i => ((d.w i).square Z (univ.image j) j).null (d.c i)
      - d.rank Z i) 0 := by
  have e := Tab.of_norm (d.wage_eq g.hit) (d.oracle.core.cube g.square)
  simpa only [sub_self] using e.sub (d.unary g.hit)

lemma dust_emit (g : v.Halo Z j) (l) :
    Tab U (d.wage v.x) (fun i =>
      (d.c i).loss ((d.w i).emit (Z ∪ v.d.A) (Z ∪ v.d.A ∪ j l) {j l} (j l) false)) 0 :=
  Tab.of_norm (d.wage_eq g.toBase.panel.raised)
    (d.oracle.core.emit g.toBase.panel.raised.toUnary (g.unary l) (g.lags l) (g.disjoint l))

lemma halo_gain [Couple] (g : v.Halo Z j) :
    Tab U (d.wage v.x) (d.extra v Z)
      (((P.t.size + Fintype.card (Edge (Fin P.t.size)) : ℕ) : ℝ) * P.ε v.pad) := by
  let l : Fin P.t.size := ⟨0,P.t.size_pos⟩
  have s := Tab.count (fun i => d.ray_gain (g.single i) (g.level i)
    (Rat.cast_nonneg.mpr (tower_pos _).le) g.bound)
  have t := Tab.count (fun e : Edge (Fin P.t.size) => d.tab_toll (g.double e.ne))
  have q := (((d.square g).add s).add t).add
    ((d.dust_emit g l).repeat_n (Fintype.card (Bits v.d.G)))
  simp only [Fintype.card_fin,mul_zero,add_zero,zero_add] at q

  rw [Nat.cast_add,add_mul]
  refine q.of_le ?_
  filter_upwards [d.stock,d.wheel_rotor v.d] with i k r
  exact (Couple.coupling k).square g.liftable g.injective g.pairs _ r.rank l

end Road

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
