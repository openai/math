module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Range

/-! # Changing the ambient basis -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

abbrev Aut (p : ℕ) [Fact p.Prime] (n : ℕ) (A : Type) [CommRing A] :=
  Vec p n A ≃ₗ[Ghost p A] Vec p n A

variable [ZeroCast A p] [PerfectRing A p] [ZeroCast B p] [PerfectRing B p]
variable (g : Aut p n A) (L : Lat p n A)

/-- Apply an automorphism to the lattice. -/
def transport : Lat p n A :=
  ofRep L.rank (g.toLinearMap.comp (inc _)) ((IsBC.equiv g).comp L.isBC)

/-- The transported lattice is canonically isomorphic as a module. -/
def transportEquiv : L.sub ≃ₗ[WittVector p A] (transport g L).sub :=
  ofRepEquiv L.rank _ ((IsBC.equiv g).comp L.isBC)

@[simp] lemma transportEquiv_apply (x : L.sub) :
    (transportEquiv g L x).val = g x.val := rfl

lemma mem_transport (x : Vec p n A) :
    x ∈ (transport g L).sub ↔ ∃ y ∈ L.sub, g y = x :=
  ⟨fun ⟨y,h⟩ => ⟨y,y.property,h⟩, fun ⟨y,h,e⟩ => ⟨⟨y,h⟩,e⟩⟩

lemma mem_transport_iff (x : Vec p n A) :
    x ∈ (transport g L).sub ↔ g.symm x ∈ L.sub := by
  rw [mem_transport]
  constructor
  · rintro ⟨y, h, rfl⟩; simpa
  · intro h; exact ⟨_, h, g.apply_symm_apply _⟩

lemma transport_mono : Monotone (transport g) :=
  fun _ _ h _ hx => (mem_transport_iff ..).mpr (h ((mem_transport_iff ..).mp hx))

@[simp] lemma transport_one : transport 1 L = L :=
  Lat.ext (Submodule.ext fun _ => mem_transport_iff ..)

lemma transport_mul (h : Aut p n A) :
    transport (g * h) L = transport g (transport h L) := by
  refine Lat.ext (Submodule.ext fun x => ?_)
  rw [mem_transport_iff, mem_transport_iff, mem_transport_iff]
  rfl

lemma map_transport (f : A →+* B) (h : Aut p n B)
    (comm : ∀ x, mapVec f (g x) = h (mapVec f x)) :
    (transport g L).map f = transport h (L.map f) :=
  map_eq' _ _ _ (transportEquiv g L) (transportEquiv h (L.map f)) _
    (L.isBC_baseMap f) fun x => (comm x.val).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Lat
