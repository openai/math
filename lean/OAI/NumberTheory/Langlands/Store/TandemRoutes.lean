module

public import OAI.NumberTheory.Langlands.Tandem
public import OAI.NumberTheory.Langlands.Routes

/-!
# Tandem stores: pulls and routes
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Store
variable {S T : Store}

instance [S.Pulls] [T.Pulls] : (S.tandem T).Pulls where
  pull {m t} h le := by
    obtain ⟨r,u,e⟩ := Pulls.pull h.1 le.1
    obtain ⟨s,v,d⟩ := Pulls.pull h.2 le.2
    exact ⟨(r,s), ⟨u,v⟩, Prod.ext e d⟩

def Routes.tandem (a : S.Routes) (b : T.Routes) : (S.tandem T).Routes where
  place v := (a.place v, b.place v)
  route f := (a.route f, b.route f)
  empty := Prod.ext a.empty b.empty
  compl _ := Prod.ext (a.compl _) (b.compl _)
  union _ _ := Prod.ext (a.union ..) (b.union ..)
  bank h := tandem_bank.mpr ⟨a.bank h, b.bank h⟩
  refl := Prod.ext a.refl b.refl
  trans _ _ := Prod.ext (a.trans ..) (b.trans ..)
  act _ _ := Prod.ext (a.act ..) (b.act ..)
  agree h := tandem_agree.mpr ⟨a.agree h, b.agree h⟩

end OAI.NumberTheory.Langlands.Store
