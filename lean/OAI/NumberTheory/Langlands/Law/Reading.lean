module

public import OAI.NumberTheory.Langlands.PortCalc
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.BiATBasic

/-!
# Port value calculus for general arrow readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {A B C D : Ac.{0}}

/-- A numerical reading on objects and arrows (usually length and rank). -/
structure Reading (C : Ac.{0}) where
  mass : C → ℝ
  rk {X Y : C} : Mor X Y → ℝ
  iso {X Y} (e : IsoA X Y) : mass X = mass Y
  sq {X X' Y Y'} {f : Mor X Y} {g : Mor X' Y'}
    (i : IsoA X X') (j : IsoA Y Y')
    (h : f ≫ₐ j.hom = i.hom ≫ₐ g) : rk f = rk g

def lengthReading [Abel C] (ℓ : Length C ℝ) : Reading C where
  mass X := ℓ X
  rk := ℓ.rk
  iso := by exact ℓ.iso
  sq i j h := by exact ℓ.respectsSplit.sq i j h

def reading (C : Ac.{0}) [Abel C] [Measured C] : Reading C := lengthReading (len _)

namespace Reading

open CategoryTheory.Langlands

def pre (r : Reading D) (F : AF C D) : Reading C where
  mass X := r.mass (F X)
  rk f := r.rk (F.map f)
  iso e := r.iso (F.iso e)
  sq i j h := r.sq (F.iso i) (F.iso j) (by simpa only [F.map_seq] using! congrArg F.map h)

theorem ext {r s : Reading C} (h : ∀ X, r.mass X = s.mass X)
    (hr : ∀ {X Y} (f : Mor X Y), r.rk f = s.rk f) : r = s := by
  have hr' : @r.rk = @s.rk := by funext; exact hr _
  have hm := funext h
  cases r; cases s
  cases hr'; cases hm; rfl

variable {ι : Type} [Fintype ι]

def vals (r : Reading C) (S : BiAF C A C) (p : Fmt C ι) : PortVal A ι :=
  (r.mass p.src, r.mass p.tgt, fun q => r.rk (Fmt.pair S p q))

theorem vals_iso (r : Reading C) (S : BiAF C A C) {p q : Fmt C ι} (e : p.Iso q) :
    r.vals S p = r.vals S q :=
  PortVal.ext (r.iso e.src) (r.iso e.tgt) fun u =>
    r.sq _ _ (Fmt.pair_iso S e (.refl u))

theorem vals_map (r : Reading D)
    {S : BiAF C A C} {T : BiAF D B D} {F : AF C D} {j : AF A B}
    (e : BiAI (T.pre F j) (S.post F)) (p : Fmt C ι) :
    (r.vals T (p.map F)).restrict j = (r.pre F).vals S p := by
  refine congrArg (fun φ : Fmt A ι → ℝ => (_, _, φ)) (funext fun q => ?_)
  refine (r.sq _ _ (Fmt.pair_biAI e p q)).trans ?_
  rw [← Fmt.map_pair]
  rfl

theorem vals_eq_of_surj {r : Reading C} {s : Reading D} {p : Fmt C ι}
    {q : Fmt D ι} {S : BiAF C A C} {T : BiAF D A D} {j : AF B A}
    (hj : j.PortSurj)
    (he : (r.vals S p).restrict j = (s.vals T q).restrict j) :
    r.vals S p = s.vals T q := by
  have h₁ := congrArg PortVal.src he
  have h₂ := congrArg PortVal.tgt he
  refine PortVal.ext h₁ h₂ fun u => ?_
  obtain ⟨b, ⟨e⟩⟩ := hj u
  refine (r.sq _ _ (Fmt.pair_iso S (.refl p) e)).symm.trans ?_
  exact (congrArg (fun v : PortVal B ι => v.rk b) he).trans
    (s.sq _ _ (Fmt.pair_iso T (.refl q) e))

open Filter Topology

variable {J : Type} {l : Filter J}

theorem tendsto_vals {s : Reading C} {r : J → Reading C}
    (S : BiAF C A C) (p : Fmt C ι)
    (h₁ : Tendsto (fun i => (r i).mass p.src) l (𝓝 (s.mass p.src)))
    (h₂ : Tendsto (fun i => (r i).mass p.tgt) l (𝓝 (s.mass p.tgt)))
    (hr : ∀ a b (f : Mor (S p.src a) (S p.tgt b)),
      Tendsto (fun i => (r i).rk f) l (𝓝 (s.rk f))) :
    Tendsto (fun i => (r i).vals S p) l (𝓝 (s.vals S p)) :=
  h₁.prodMk_nhds (h₂.prodMk_nhds
    (tendsto_pi_nhds.mpr fun q => hr _ _ (Fmt.pair S p q)))

variable [Tensor C] [Tensor D]

abbrev port (r : Reading C) (p : Fmt C ι) (j : AF A C) : PortVal A ι :=
  r.vals ((tensorBi C).pre (AF.id _) j) p

theorem port_coeff (r : Reading C) (p : Fmt C ι) {j k : AF A C} (e : AI j k) :
    r.port p j = r.port p k :=
  PortVal.ext rfl rfl fun q =>
    r.sq _ _ (Fmt.pair_iso (tensorBi C) (.refl p) (.ofAI q e))

theorem port_restrict (r : Reading C) (p : Fmt C ι) (j : AF A C) (k : AF B A) :
    (r.port p j).restrict k = r.port p (k.seq j) := rfl

theorem port_map (r : Reading D) (p : Fmt C ι) (F : TFun C D) (j : AF A C) :
    r.port (p.map F.toAF) (j.seq F.toAF) = (r.pre F.toAF).port p j :=
  r.vals_map (T := tensorBi D) (j := j.seq F.toAF)
    ⟨fun X a => F.mul X (j a), fun f g => F.mul_nat f (j.map g)⟩ p

end Reading
end OAI.NumberTheory.Langlands.Law
