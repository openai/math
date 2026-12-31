module

public import OAI.NumberTheory.Langlands.Law.Port

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac

/-- Measurements of a port (cf `Law.port`). Product topology. -/
abbrev PortVal (A : Ac.{0}) (ι : Type) := ℝ × ℝ × (Fmt A ι → ℝ)

variable {A B C : Ac.{0}} {ι : Type}

namespace PortVal

abbrev src (v : PortVal A ι) : ℝ := v.1
abbrev tgt (v : PortVal A ι) : ℝ := v.2.1
abbrev rk (v : PortVal A ι) : Fmt A ι → ℝ := v.2.2

theorem ext {v w : PortVal A ι} (hs : v.src = w.src) (ht : v.tgt = w.tgt)
    (h : ∀ q, v.rk q = w.rk q) : v = w :=
  Prod.ext hs (Prod.ext ht (funext h))

def restrict (v : PortVal B ι) (j : AF A B) : PortVal A ι :=
  (v.src, v.tgt, fun q => v.rk (q.map j))

theorem continuous_restrict (j : AF A B) : Continuous fun v : PortVal B ι => v.restrict j :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_pi fun q => (continuous_apply (q.map j)).comp continuous_snd.snd))

variable [Abel A] [Measured A] [Tensor A] [Fintype ι]

def Admissible (v : PortVal A ι) : Prop := AdmissiblePort A v.src v.tgt v.rk

theorem isClosed_admissible : IsClosed {v : PortVal A ι | v.Admissible} :=
  isClosed_closure

end PortVal

variable [Abel C] [Measured C] [Fintype ι]

/-- Measurements of the tuple under coefficient action `S`. -/
def Fmt.portVal (p : Fmt C ι) (S : BiAF C A C) : PortVal A ι :=
  (len C p.src, len C p.tgt, fun q => (len C).rk (Fmt.pair S p q))

theorem Fmt.portVal_restrict (p : Fmt C ι) (S : BiAF C B C) (j : AF A B) :
    (p.portVal S).restrict j = p.portVal (S.pre (AF.id _) j) := rfl

theorem port_eq_portVal [Tensor C] (p : Fmt C ι) (j : AF A C) :
    port p j = p.portVal ((tensorBi C).pre (AF.id _) j) := rfl

end OAI.NumberTheory.Langlands.Law
