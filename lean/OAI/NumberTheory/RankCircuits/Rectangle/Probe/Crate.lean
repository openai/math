module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Canon
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Flat

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

def crate (k d : ℕ) : P.Lattice :=
  P.pp^k ◉ P.O ⊔ P.uu^d ◉ P.O


lemma crate_O (k d) : P.crate k d ≤ P.O :=
  sup_le (pp_le ..) (uu_le ..)

lemma crate_ι {k d} {x : P.T} :
    P.ι x ∈ P.crate k d ↔ x ∈ (⟨k,d⟩ : P.Pane).slab := by
  simp only [crate, Submodule.mem_sup, mem_shift, pp_pow, uu_pow, mem_O, Pane.slab, mem_box]
  constructor
  · rintro ⟨_,⟨_,⟨y,rfl⟩,rfl⟩,_,⟨_,⟨z,rfl⟩,rfl⟩,e⟩
    exact ⟨y,z,P.inject (by rw [map_add,map_mul,map_mul,e])⟩
  · rintro ⟨y,z,rfl⟩
    exact ⟨_,⟨_,⟨y,rfl⟩,rfl⟩,_,⟨_,⟨z,rfl⟩,rfl⟩,by rw [map_add,map_mul,map_mul]⟩




variable {L : Type}

abbrev Rack (L : Type) := Submodule P.T (L → P.F)

def push : (L → P.T) →ₗ[P.T] (L → P.F) :=
  LinearMap.piMap fun _ => P.incl

def trace (X : P.Rack L) : Plane P L := X.comap P.push

lemma push_range : (P.push (L := L)).range = lanes L P.O := by
  ext x
  rw [mem_lanes]
  exact ⟨fun ⟨y,e⟩ i => e ▸ P.ι_O _,fun h =>
    by choose y hy using h; exact ⟨y,funext hy⟩⟩

lemma rix_trace (X : P.Rack L) : rix (P.trace X) ⊤ = rix X (lanes L P.O) := by
  rw [trace,rix_comap,Submodule.map_top,push_range]

lemma trace_crate (D : P.Pane) : P.trace (lanes L (P.crate D.k D.d)) = D.plinth L := by
  ext x
  rw [trace,Submodule.mem_comap,mem_lanes, Pane.plinth, mem_lanes]
  exact forall_congr' (fun _ => P.crate_ι)

open Module


lemma rix_crate (k d) : rix (P.crate k d) P.O = P.q ^ (k*d*finrank ℚ K) := by
  have := P.rix_trace (lanes Unit (P.crate k d))
  rw [rix_lanes, Nat.card_unique, pow_one, P.trace_crate ⟨k,d⟩] at this
  rw [← this, ← rix_flat (RingOfIntegers.basis K), Pane.flat_plinth, flat_top,
    Pane.rix_floor, finrank_eq_nat_card_basis (integralBasis K),
    Nat.card_prod, Nat.card_unique, one_mul]

lemma crate_link (k d) : Linked (P.crate k d) P.O :=
  linked_of_le (P.crate_O ..) (by rw [rix_crate]; exact pow_ne_zero _ P.q_ne)

lemma length_crate (k d) : P.len (P.crate k d) P.O = k*d*finrank ℚ K * P.μ := by
  rw [P.len_pow (P.rix_crate ..)]
  push_cast
  rfl

lemma Linked.lanes {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    {X Y : Submodule R M} (h : Linked X Y) (L : Type) [Finite L] :
    Linked (lanes L X) (lanes L Y) := by
  simp only [Linked, rix_lanes]; exact ⟨pow_ne_zero _ h.1,pow_ne_zero _ h.2⟩

end OAI.NumberTheory.RankCircuits.WPrism
