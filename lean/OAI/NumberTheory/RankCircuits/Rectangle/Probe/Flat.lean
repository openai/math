module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Ray

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

open Module Pane
variable {K : Type} [Field K] {L ι : Type} [Fintype ι]
  (b : Basis ι ℤ (𝓞 K))

/-- Horizontal coordinates on an integral signal -/
def stave : (L → 𝓞 K) →+ (L × ι → ℤ) where
  toFun x j := b.repr (x j.1) j.2
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

section Raw
variable {R : Type*} [CommRing R]

def xray : (L → Over K R) ≃ₗ[R] (L × ι → R) where
  toFun x j := Over.coord b j.2 (x j.1)
  invFun y i := (Over.surj b (fun t => y (i,t))).choose
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv x := funext fun i =>
    Over.ext b ((Over.surj b (fun t => Over.coord b t (x i))).choose_spec)
  right_inv y := funext fun j => (Over.surj b (fun t => y (j.1,t))).choose_spec j.2

lemma xray_apply (x : L → Over K R) (j) :
    xray b x j = Over.coord b j.2 (x j.1) := rfl

end Raw

variable [NumberField K] {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}

abbrev Plane (P : WPrism ν J) (L : Type) := Submodule P.T (L → P.T)


def flat (X : Plane P L) : Subspace P (L × ι) :=
  (X.restrictScalars P.R).map (xray b).toLinearMap

lemma xray_flat {X : Plane P L} {x} : xray b x ∈ flat b X ↔ x ∈ X :=
  ⟨fun ⟨_,m,e⟩ => ((xray b).injective e) ▸ m, fun m => ⟨_,m,rfl⟩⟩

lemma flat_le {X Y : Plane P L} : flat b X ≤ flat b Y ↔ X ≤ Y := by
  constructor
  · intro h _ m
    exact (xray_flat b).mp (h ((xray_flat b).mpr m))
  · exact fun h => Submodule.map_mono h

lemma flat_top : flat b (⊤ : Plane P L) = ⊤ := by
  apply top_unique
  rintro y _
  obtain ⟨x,rfl⟩ := (xray b).surjective y
  exact (xray_flat b).mpr Submodule.mem_top

lemma rix_restrict {T : Type} [CommRing T] (R : Type) [CommRing R] [Algebra R T]
    {M : Type} [AddCommGroup M] [Module T M] [Module R M] [IsScalarTower R T M]
    (X Y : Submodule T M) :
    rix (X.restrictScalars R) (Y.restrictScalars R) = rix X Y := rfl

lemma rix_flat (X Y : Plane P L) : rix (flat b X) (flat b Y) = rix X Y := by
  rw [flat,flat,rix_map _ (xray b).injective,rix_restrict]

lemma len_flat (X Y : Plane P L) : P.len (flat b X) (flat b Y) = P.len X Y := by
  rw [len,rix_flat,len]

lemma colength_flat (X : Plane P L) : P.len (flat b X) ⊤ = P.len X ⊤ := by
  rw [← flat_top b, len_flat]


namespace Pane
variable (D : P.Pane)

/-- rectangle in T -/
def slab := box (P.pi ^ D.k) (P.U ^ D.d)

lemma coord_slab {x : P.T} :
    x ∈ D.slab ↔ ∀ t, Over.coord b t x ∈ D.ideal := by
  have e : Over.ofL K ((p.val : P.R)^D.k) = P.pi ^ D.k := by rw [map_pow,map_natCast]
  have f : Over.ofL K (P.u^D.d) = P.U ^ D.d := map_pow _ _ _
  constructor
  · intro m t
    obtain ⟨y,z,rfl⟩ := mem_box.mp m
    rw [← e, ← f, map_add, Over.coord_ofL_mul, Over.coord_ofL_mul]
    exact mem_box.mpr ⟨_,_,rfl⟩
  · intro m
    have into : D.ideal ≤ D.slab.comap (Over.ofL K) := by
      apply box_le
      · rw [Ideal.mem_comap,e]; exact box_left _ _
      · rw [Ideal.mem_comap,f]; exact box_right _ _
    rw [← Over.expand b x]
    exact sum_mem (fun i _ => Ideal.mul_mem_right _ _ (into (m i)))

def plinth (L) : Plane P L := lanes L D.slab

lemma flat_plinth : flat b (D.plinth L) = D.floor (L × ι) := by
  ext y
  obtain ⟨x,rfl⟩ := (xray b).surjective y
  rw [xray_flat,plinth,mem_lanes,floor,mem_lanes,Prod.forall]
  simp_rw [D.coord_slab b,xray_apply]

end Pane
end OAI.NumberTheory.RankCircuits.WPrism
