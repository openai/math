module
public import OAI.NumberTheory.Langlands.LatticeModifications.Take.Headroom
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Blaze
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Carry

/-! # Booth crew -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open FieldSetup Insertion
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p} {h : Hall u l}
  {x : h.Blaze}

open Engine Rates Filter _root_.Topology

namespace Hall.Blaze

abbrev booth (d : x.Dock) : Take := ⟨{d.val},x.W⟩
abbrev micro (d : x.Dock) (i) := h.r.micro i d
abbrev bin (d : x.Dock) (i) := (booth d).stock h.r.x (micro d i)

variable (d : x.Dock)

lemma booth_sub : (booth d).badges ⊆ h.A :=
  Finset.singleton_subset_iff.mpr (x.mem d)

lemma uniform (i) : (booth d).Uniform (h.r.lens i) (micro d i) := by
  intro b hb
  obtain rfl := Finset.mem_singleton.mp hb
  rfl

lemma big : BigMicro u.U (micro d) :=
  h.valid.flight.big d (x.mem d)

abbrev sign (i) : (bin d i).Leaf → x.Dock :=
  fun _ => d

lemma tendsto_capacity :
    Tendsto (fun i => capacity S.clock (sign d i) d) u.U.f
      (𝓝 (x.width d / Fintype.card S.clock.Variant)) := by
  let route : (booth d).badges → x.Dock := fun _ => d
  have inj : Function.Injective route := fun a b _ =>
    Subtype.ext ((Finset.mem_singleton.mp a.prop).trans (Finset.mem_singleton.mp b.prop).symm)
  exact (booth d).tendsto_capacity_route h.r.x S.clock (big d) inj
    ⟨d.val,Finset.mem_singleton_self _⟩



abbrev tune {i} (z : h.pose i) : (bin d i).Songs S.chassis p :=
  (booth d).songs h.r.x (micro d i) (h.r.s i) z
    (fun _ hb => Finset.mem_image_of_mem _ (booth_sub d hb))

lemma carry (x : h.Blaze) : Carry h.A x.P x.Q (Finset.univ : Finset x.Dock) booth where
  nil e := by
    obtain ⟨b,hb⟩ := x.nonempty
    exact (Finset.notMem_empty _ (e ▸ Finset.mem_univ (⟨b,hb⟩ : x.Dock))).elim
  split b hb g := by
    rw [x.union]
    change (x.W b g || x.Q b g) = true ↔ _
    rw [Bool.or_eq_true]
    refine or_congr ?_ Iff.rfl
    constructor
    · intro t
      have hd : b ∈ x.docks := by
        by_contra ne
        rw [x.empty hb ne] at t
        exact Bool.false_ne_true t
      exact ⟨⟨b,hd⟩,Finset.mem_univ _,Finset.mem_singleton_self _,t⟩
    · rintro ⟨_,_,_,t⟩; exact t
  exclusive j _ b hb g t := by
    refine ⟨by rw [x.apart b g t]; decide, ?_⟩
    intro k _ hk _
    exact Subtype.ext ((Finset.mem_singleton.mp hb).symm.trans (Finset.mem_singleton.mp hk))

end Hall.Blaze
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
