module

public import OAI.NumberTheory.Langlands.LatticeModifications.Join
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Predict
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leaf.Price

/-!
# Carry a deposit from a later formula verification to a rig

A deposit means normal formula(s) for the script, realized
at some depth split with given fee.

* From predictions on supports, reach a deposit on some refinement:
  `later_deposit`.
* Transport along cell arrows to reach a deposit on a rig, hence
  a song: `Song.of_travel`. The script is carried along a quote leg,
  so the evaluations accord with the original leaf price.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Lab Ordnance

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

namespace Counter

/-- Both symbol formulas (one in the trace case) hold at
some split realizing the given fee. -/
def Deposit (Q : Counter S σ) (p : Regalia S.Panel)
    (u : S.Panel → σ → ℝ) (maker : Prop) (n : ℕ+)
    (s : Q.desk.Script) (fee : VDivR Q.M.param) :=
  ∃ v w : Q.E, v + w = (n:ℕ) • Q.desk.top ∧
    Q.costs.eCost v = fee ∧ Q.Report p u maker 1 s v w

variable {P Q : Counter S σ} {p : Regalia S.Panel}
    {u : S.Panel → σ → ℝ} {maker : Prop} {n : ℕ+}

lemma Deposit.transport {s : Q.desk.Script} {fee}
    (h : Q.Deposit p u maker n s fee) (health : P.Healthy)
    {f : Q.Map P} (hf : f.Good) (e : f.base = LinearMap.id)
    (top : f.fee (VDivR.scalar _) = VDivR.scalar _) :
    P.Deposit p u maker n ((hf.deskHom health).script s) (f.fee fee) := by
  obtain ⟨v,w,sum,rfl,rep⟩ := h
  refine ⟨_,_,?_,?_,rep.transport (hf.hom_horizontal health e)⟩
  · rw [← map_add,sum,map_nsmul,hf.hom_top health top]
  · exact hf.eCost_depth health v

end Counter

namespace Ordnance

structure Dais (A : Ordnance S) (d : Dial S σ) : Prop where
  body : A.Body
  valid : d.Valid

variable {A : Ordnance S} {d : Dial S σ}

namespace Dais

variable (h : A.Dais d) {O P U : Layer S} {X : A.Cell O} {Y : A.Cell P} {Z : A.Cell U}

abbrev Q (_ : A.Dais d) (X : A.Cell O) := (A.chamber d).q X

lemma health (X : A.Cell O) : (h.Q X).Healthy :=
  (chamber_valid h.body h.valid).healthy h.body True.intro

def step (a : X.Arrow Y) : (h.Q X).Map (h.Q Y) :=
  (A.chamber d).token _ LinearMap.id a

lemma good (a : X.Arrow Y) : (h.step a).Good :=
  Edition.Into.token_good h.body (chamber_valid h.body h.valid) (.refl _) True.intro True.intro a

omit [Finite σ] in
lemma step_trans (a : X.Arrow Y) (b : Y.Arrow Z) :
    h.step (a.trans b) = (h.step b).comp (h.step a) := by
  unfold step Edition.token
  rw [a.transplant_trans]
  rfl

def hom (a : X.Arrow Y) := (h.good a).deskHom (h.health Y)

lemma hom_trans (a : X.Arrow Y) (b : Y.Arrow Z) :
    h.hom (a.trans b) = (h.hom b).comp (h.hom a) := by
  rw [hom,hom,hom,← (h.good b).deskHom_comp]
  congr 1
  exact h.step_trans a b

/-- Receipt after an arrow: the transported script and fee admit
the deposit formulas. -/
def Travel (p : Regalia S.Panel) (u : S.Panel → σ → ℝ) (maker : Prop) (n : ℕ+)
    (s : (h.Q X).desk.Script) (fee : VDivR X.farm.param) (a : X.Arrow Y) :=
  (h.Q Y).Deposit p u maker n ((h.hom a).script s) (a.transplant.fee fee)

variable {h} {p : Regalia S.Panel} {u : S.Panel → σ → ℝ} {maker : Prop} {n : ℕ+}

lemma Travel.up {s fee} {a : X.Arrow Y}
    (r : h.Travel p u maker n s fee a) (b : Y.Arrow Z) :
    h.Travel p u maker n s fee (a.trans b) := by
  rw [Travel,a.transplant_trans,h.hom_trans,Desk.Hom.script_comp]
  exact Counter.Deposit.transport r (h.health Z) (h.good b) rfl b.scalar

end Dais

def Leaf.verse (d : Dial S σ) (l : A.Leaf σ) : A.Verse d where
  value := l.price
  rates t r y := l.val.q.dir.Cheap l.script t r (l.val.q.dir.old.vec y)

end Ordnance

namespace Brocade

variable [PlateauAPI R] {A : Ordnance S} {d : Dial S σ}
    {m : Brocade S} {c : m.Seal A.D} {n : ℕ+} {p : Regalia S.Panel}
    {u : S.Panel → σ → ℝ} {U : Set A.D.Stone} {maker : Prop}

/-- A leaf song is realized once we have a quote leg and a deposit. -/
lemma Song.of_deposit (tr : m.Trade A c n) (h : A.Dais d) (l : A.Leaf σ)
    {X : A.Rig} {active : (A.alcove d).shelf.Active X}
    (k : l.val.Leg ((A.alcove d).quote X active) Eq LinearMap.id)
    {fee} (priced : m.Prices c n U X fee)
    (deposit : (h.Q X.cell).Deposit p u maker n (k.hom.script l.script) fee) :
    m.Song c n u U p maker 1 (l.verse d) := by
  obtain ⟨v,w,sum,rfl,rep⟩ := deposit
  let g : A.Award d := ⟨X,v,w,k.hom.script l.script⟩
  refine Song.of_award tr h.body h.valid g
    ⟨active,k.eligible l.eligible,sum⟩ rep priced
    ⟨fun _ t => (Leaf.price_eq t k).symm, ?_⟩
  intro t r y cheap
  change l.val.q.dir.Cheap _ _ _ _ at cheap
  rw [Counter.dir_old_vec] at cheap
  have e : k.hom.route.vec (l.val.q.hor y) = g.Q.hor y :=
    k.good.hom_horizontal active.healthy k.base y
  rw [Award.Cheap,← e]
  exact cheap.pass k.pass

lemma Song.of_travel (tr : m.Trade A c n) (h : A.Dais d) (l : A.Leaf σ)
    {X : A.Rig} {active : (A.alcove d).shelf.Active X}
    (k : l.val.Leg ((A.alcove d).quote X active) Eq LinearMap.id)
    {O} {Y : A.Cell O} {s fee} {a : Y.Arrow X.cell}
    (travel : h.Travel p u maker n s fee a)
    (priced : m.Prices c n U X (a.transplant.fee fee))
    (carry : k.hom.script l.script = (h.hom a).script s) :
    m.Song c n u U p maker 1 (l.verse d) :=
  Song.of_deposit tr h l k priced (by rw [carry]; exact travel)

end Brocade
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion

open AG

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
    {B : Battalion S σ} [B.Rich]

/-- Reach a deposit by refinement, provided this refinement
preserves the depth scale (as in chamber applications). -/
def LaterDeposit (i : B.I) (s : (B.q i).desk.Script) (p : Regalia S.Panel)
    (u : S.Panel → σ → ℝ) (maker : Prop) (n : ℕ+) (fee : VDivR (B.q i).M.param) :=
  ∃ j, ∃ f : B.Move i j, f.ref.fee (VDivR.scalar _) = VDivR.scalar _ →
    (B.q j).Deposit p u maker n (f.script s) (f.ref.fee fee)

variable {i : B.I} {s : (B.q i).desk.Script} {p : Regalia S.Panel}
    {u : S.Panel → σ → ℝ} {maker : Prop} {n : ℕ+} {fee rest : VDivR (B.q i).M.param}

private lemma move_npoly {j : B.I} (f : B.Move i j)
    (p : Regalia S.Panel) (u : S.Panel → σ → ℝ) (d) :
    f.poly ((B.q i).npoly p u d) = (B.q j).npoly p u (f.depth d) :=
  poly_npoly (f.good.hom_horizontal (B.healthy _) rfl) _

lemma later_deposit
    (eff : VDivR.Eff fee) (other : VDivR.Eff rest)
    (sum : fee + rest = (n:ℕ) • VDivR.scalar _)
    (win : Predict i s ((B.q i).M.supp fee) ((B.q i).npoly p u 0))
    (shell : maker → ∀ v : (B.q i).E, (B.q i).costs.eCost v = fee →
      Predict i s ((B.q i).M.supp rest) ((B.q i).npoly p u 0 - (B.q i).npoly p u v)) :
    LaterDeposit i s p u maker n fee := by
  have full := (B.healthy i).full
  obtain ⟨v,rfl⟩ := full.range_eCost eff
  obtain ⟨w,rfl⟩ := full.range_eCost other
  have vw : v + w = (n:ℕ) • (B.q i).desk.top := full.eCost_inj <| by
    rw [map_add,sum,map_nsmul]
    exact congrArg _ (B.q i).costs.eCost_scalar.symm
  have late : Later i fun j f => maker →
      (B.q j).desk.Formula (f.script s) [f.depth w] ((B.q j).npoly p u 0 -
        (B.q j).npoly p u (f.depth v)) := by
    by_cases h : maker
    · refine ((shell h v rfl).later (d:=w) (Set.Subset.refl _)).mono fun j f r _ => ?_
      rwa [map_sub,move_npoly,move_npoly,map_zero] at r
    exact .always fun _ _ t => (h t).elim

  obtain ⟨j,f,h₁,h₂⟩ := ((win.later (d:=v) (Set.Subset.refl _)).and late).some
  rw [move_npoly,map_zero] at h₁
  refine ⟨j,f, fun top => ⟨f.depth v,f.depth w,?_,f.eCost_depth _,by simpa,h₂⟩⟩
  have t : f.depth (B.q i).desk.top = _ := f.good.hom_top (B.healthy _) top
  rw [← map_add,vw,map_nsmul,t]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
