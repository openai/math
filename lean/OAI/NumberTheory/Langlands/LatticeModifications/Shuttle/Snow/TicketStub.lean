module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Glacier.Port

/-!
# Paying at ports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT Quilt
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}



open scoped Topology
variable {s : Station I}

/-- Exact stamp normalization; independent of station deadlines. -/
def frank (M : Machine I) (s : Station I) (m : I → Marker) : Stamp M where
  mark := m
  aux i := ((M.bench i).has_rank (1 / s.unit m i)
    (one_div_nonneg.mpr ((s.s i).unit_pos _).le)).choose

def Even (s : Station I) (μ : Stamp M) :=
  ∀ i, (M.bench i).rank (μ.aux i) = 1 / s.unit μ.mark i

lemma even (M : Machine I) (s : Station I) (m : I → Marker) :
    Even s (frank M s m) :=
  fun i => ((M.bench i).has_rank (1 / s.unit m i)
    (one_div_nonneg.mpr ((s.s i).unit_pos _).le)).choose_spec

variable {μ : Stamp M}

lemma Even.rate (e : Even s μ) (i) : s.unit μ.mark i * (M.bench i).rank (μ.aux i) = 1 := by
  rw [e,one_div,Station.unit,mul_inv_cancel₀ ((s.s i).unit_pos _).ne']

lemma Even.factor (e : Even s μ) :
    Tendsto (fun i => s.unit μ.mark i * (M.bench i).rank (μ.aux i)) s.U.f (𝓝 1) :=
  tendsto_const_nhds.congr fun _ => (e.rate _).symm

lemma final_frank (f : μ.Final s) : (frank M s μ.mark).Final s :=
  ⟨⟨f.1.allowed,f.1.mark,f.1.spare,(even _ _ _).factor⟩,f.2⟩

def charge (μ : Stamp M) (bill : I → Grade) : Post M :=
  fun i => Pkt.atom (bill i) (μ.aux i)

lemma Even.post (e : Even s μ) (bill) :
    Cargo s (charge μ bill) bare bill 0 (s.unit μ.mark) := by
  refine ⟨⟨_,_,⟨.empty,?_⟩,.const (s.F.supports_zero),le_rfl⟩,1,?_⟩
  · exact .of_forall fun i _ => ⟨_,le_rfl,
      show deg ∅ + _ = bill i by simp, Tokens.width_empty⟩
  · refine .of_forall fun i => ?_
    change (∑ _ : Unit, (M.bench i).rank (μ.aux i)) * _ ≤ 1
    simpa using le_of_eq ((mul_comm ..).trans (e.rate i))

namespace Glacier.Port

variable {g : Glacier H r}

/-- Stamp charge for a port visit. -/
structure Visit (p : g.Port) where
  stamp : Stamp M
  normal : stamp.Normal H.st
  even : Even H.st stamp
  fits {k} : Patch H.st k → Inside H.st k (cup g.G p.P) → H.st.Before k stamp.text
  bill : I → Grade
  total : p.debt + bill =ᶠ[H.st.U.f] dues stamp.text

def land (p : g.Port) (f : μ.Final H.st) (e : Even H.st μ) : p.Visit where
  stamp := μ
  normal := f.1
  even := e
  fits a _ := f.2 _ a.1 a.2
  bill := dues μ.text - p.debt
  total := by rw [add_sub_cancel]

namespace Visit
variable {p : g.Port} (v : p.Visit)

abbrev query := charge v.stamp v.bill

lemma young {x k} (a : Cargo H.st x k p.debt 0)
    (e : Inside H.st k (cup g.G p.P)) :
    Young H.st (x.mul v.query) k v.stamp :=
  ⟨v.normal,(a.bare_mul (v.even.post _)).changeDebt v.total,v.fits a.patch e⟩

lemma on {x} (a : p.Carries x) :
    Young H.st ((slot M x).mul v.query) (p.cut x).w v.stamp :=
  v.young (a.pack p) (p.basin a.wide)

end Visit
end Glacier.Port
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
