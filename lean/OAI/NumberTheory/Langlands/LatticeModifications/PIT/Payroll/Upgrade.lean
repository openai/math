module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Levy
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Cutoff

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {p q r : Sheet M.N D}
variable [Serre.Available.{0}] {k l : Bool} {f : MX M p.box q.box}


omit [Serre.Available] in
lemma final_balanced {i : Stamp M} (a : i.Normal s) (w : WellStocked s.U s.K s.F) :
    ∃ n : Stamp M, n.Final s ∧ Stamp.Balanced s i n := by
  obtain ⟨t,b⟩ := Upper.cutoff M w
  choose x e using fun j => (M.bench j).has_rank (i.scale s j / s.unit t.mark j)
    (div_nonneg (mul_nonneg (s.unit_pos _ _).le (Bench.rank_nonneg ..)) (s.unit_pos _ _).le)
  let n : Stamp M := ⟨t.mark,x⟩
  have k (j) : i.scale s j = n.scale s j := by
    show _ = s.unit t.mark j * (M.bench j).rank (x j)
    rw [e,mul_div_cancel₀ _ (s.unit_pos _ _).ne']
  have q : n.Normal s :=
    ⟨b.1.allowed, b.1.mark, b.1.spare, a.factor.congr k⟩
  exact ⟨n, ⟨q,b.2⟩, a.scaled.toLies, q.scaled.toLies, .of_forall k⟩

def PatchStable (s : Station I) (o : Office M D) (h : Heading D ι) :=
  ∀ (n : Stamp M), n.Final s → ∀ {a b}, Patch s a b →
    ∀ {p q : Sheet M.N D} {k} {f : MX M p.box q.box},
    Feed s ⟨n,a⟩ p → Feed s ⟨n,a⟩ q → Feed s ⟨n,b⟩ p → Feed s ⟨n,b⟩ q →
      (Bill s o h p q k f ⟨n,a⟩ ↔ Bill s o h p q k f ⟨n,b⟩)

omit [Serre.Available] [AddCommGroup D] in
private lemma feed {n : Stamp M} (j : n.Final s) {a : Sheet M.N D}
    (ha : FreeParcel s a) (d : Off s a.box.use p.box.use)
    (hp : FreeParcel s p) : Feed s ⟨n,a⟩ p :=
  ⟨final_ok j ha,hp,final_use j hp.usage d⟩

lemma Firm.upgradeSky (v : Firm s o h B) (z : PatchStable s o h) :
    ClearSky s o h := by
  intro p q k f A hp hq ha g x a b c
  refine upgrade (P := Bill s o h p q k f) (fuel v.w.stock)
    (hp.usage.union hq.usage) ha ?_ ?_ ?_ x a (b.union c)
  · intro y u t
    obtain ⟨n,j,e⟩ := final_balanced u.stamp v.w.stock
    obtain ⟨l,t⟩ := use_more.mp t
    exact ⟨n,j,(v.restamp e ⟨u,hp,l⟩ ⟨u,hq,t⟩
      (feed j u.parcel l.1 hp) (feed j u.parcel t.1 hq)).mpr⟩
  · intro n j b c hb hc lb lc e
    obtain ⟨pb,qb⟩ := off_right.mp lb
    obtain ⟨pc,qc⟩ := off_right.mp lc
    exact z n j e (feed j hb pb hp) (feed j hb qb hq) (feed j hc pc hp) (feed j hc qc hq)
  · intro y u t
    exact g y u (use_more.mp t).1 (use_more.mp t).2

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
