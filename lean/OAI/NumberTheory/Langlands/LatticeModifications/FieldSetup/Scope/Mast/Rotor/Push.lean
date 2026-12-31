module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Routes
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor.Extraction

/-!
# Updraft at a neutral slot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor

open MGL Gale Quake Tags.String Tori

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

lemma upwind [Wall.MatchAPI] [ShuntingAPI] [MastAPI l]
    (hs : S.Strong p) : l.Upwind := by
  intro y Z v₀ w k solo op neutral s
  let a : l.Mast := ⟨_, s, neutral s⟩
  obtain ⟨x₀,δ,af⟩ := MastAPI.afloat hs a (v₀.tag k)
  obtain ⟨r,t,_,_,tol⟩ := op.local_toll
  obtain ⟨B,_,pump⟩ := ShuntingAPI.braid l 1
  obtain ⟨P₀,_,extract⟩ := extraction (l := l) w B r
  refine ⟨x₀, max δ t, P₀, fun P hP => ?_⟩
  obtain ⟨C,K,hC,ex⟩ := extract P hP
  obtain ⟨L,af⟩ := af C hC
  let price := max 1 (max L (2*K + L))
  have hp : 0 < price := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨price,hp,fun n => ?_⟩
  obtain ⟨m,af⟩ := af (n+1)
  refine ⟨m+1,fun h => ?_⟩
  obtain ⟨N,af⟩ := af (h+1)
  let n₀ := n + m + h + N + B + 1
  refine ⟨n₀,fun n' hn v tag rain allowed H ε f b cl => ?_⟩
  -- No alignment braid needed; ride at s is identity.
  have tol := tol (v.quake k) rfl (tag.mono (le_max_right ..))
  obtain ⟨o,bra,roll⟩ := Mast.rotor (a := a) (z := v.tag k) (u := s)
    tol le_rfl (.nil _ _)
  have same (x) : o.ride s x = x := by
    rw [roll]
    exact tol.complete.unify_string s _
  have pumps : o.Pumps B r := fun i => pump le_rfl (bra i) _
  obtain ⟨u,test,recov⟩ := ex v solo o pumps N (by omega) (by omega) f b cl

  -- Recover the selected scalar box lift in a new forecast.
  obtain ⟨d,hd,x,hx,eq⟩ := o.exists_pose solo b rfl cl.tier
  obtain ⟨e,he,y,hy,sync,v₁,cheap,high,low⟩ :=
    af _ (tag.mono (le_max_left ..)) u test d hd x hx
  have tier := o.tier solo b (d := (e,y)) he hy
  obtain ⟨g,hg⟩ := recov.select (e,y) (cl.admits rfl (tier.mono (by omega)))
  rw [← same y] at sync
  refine ⟨g,o.pose solo b (e,y),v₁-K, ⟨rfl,tier,?_,?_,?_⟩,sync⟩
  · have ad : o.pose solo b (d,x) ∈ allowed := by
      rw [eq]
      exact cl.admits rfl (cl.tier.mono (by omega))
    have bound := (abs_le.mp (recov.estimate ad)).2
    rw [eq] at bound
    dsimp at bound
    linarith only [bound,cheap]
  · intro camp good z heq
    refine ((hg _ good z).1 heq).trans ?_
    dsimp
    have pay : 2*K + L ≤ price := le_max_of_le_right (le_max_right ..)
    linarith only [high,pay]
  · intro camp good z ht lab off spirit
    obtain ⟨e',_,y',hy',eq'⟩ := o.exists_pose solo b off ht
    rw [← eq'] at lab spirit
    obtain rfl : e' = e := congrFun lab k
    refine le_trans ?_ ((hg _ good z).2 (e',y') ?_ eq'.symm)
    · change (o.ride s y').spirit = (o.ride s y).spirit at spirit
      rw [same, same] at spirit
      have pay : L ≤ price := le_max_of_le_right (le_max_left ..)
      dsimp
      linarith only [low y' hy' spirit,pay]
    · rw [eq']
      exact cl.admits off (ht.mono (by omega))

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor
