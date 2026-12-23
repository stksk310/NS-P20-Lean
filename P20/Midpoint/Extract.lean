module

public import P20.Midpoint.Bridge

@[expose] public section

namespace P20.NS
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable (S : NS)
variable {a x i j k f r s : Int}

theorem extractai_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (nox : ¬S.Uses v x) (noj : ¬S.Uses v j) (nok : ¬S.Uses v k) :
    ∃ A I, v=(word5 a x i j k A 0 I 0 0) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff ux nox
  have hj := S.noCoeff uj noj
  have hk := S.noCoeff uk nok
  subst X J K
  exact ⟨A,I,e⟩

theorem extractai_a (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v a)
    (nox : ¬S.Uses v x) (noj : ¬S.Uses v j) (nok : ¬S.Uses v k) :
    ∃ A I, v=(word5 a x i j k A 0 I 0 0) ∧ 1≤A := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.ha.1 (by omega : a=v-(v-a)))) nox
  have hj := S.noCoeff (fun p => S.usesMore (uj p) (S.via g.ha.1 (by omega : a=v-(v-a)))) noj
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.ha.1 (by omega : a=v-(v-a)))) nok
  subst X J K
  refine ⟨A+1,I,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractai_i (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v i)
    (nox : ¬S.Uses v x) (noj : ¬S.Uses v j) (nok : ¬S.Uses v k) :
    ∃ A I, v=(word5 a x i j k A 0 I 0 0) ∧ 1≤I := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.hi.1 (by omega : i=v-(v-i)))) nox
  have hj := S.noCoeff (fun p => S.usesMore (uj p) (S.via g.hi.1 (by omega : i=v-(v-i)))) noj
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.hi.1 (by omega : i=v-(v-i)))) nok
  subst X J K
  refine ⟨A,I+1,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractaij_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (nox : ¬S.Uses v x) (nok : ¬S.Uses v k) :
    ∃ A I J, v=(word5 a x i j k A 0 I J 0) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff ux nox
  have hk := S.noCoeff uk nok
  subst X K
  exact ⟨A,I,J,e⟩

theorem extractaijk_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (nox : ¬S.Uses v x) :
    ∃ A I J K, v=(word5 a x i j k A 0 I J K) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff ux nox
  subst X
  exact ⟨A,I,J,K,e⟩

theorem extractaik_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (nox : ¬S.Uses v x) (noj : ¬S.Uses v j) :
    ∃ A I K, v=(word5 a x i j k A 0 I 0 K) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff ux nox
  have hj := S.noCoeff uj noj
  subst X J
  exact ⟨A,I,K,e⟩

theorem extractaj_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (nox : ¬S.Uses v x) (noi : ¬S.Uses v i) (nok : ¬S.Uses v k) :
    ∃ A J, v=(word5 a x i j k A 0 0 J 0) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff ux nox
  have hi := S.noCoeff ui noi
  have hk := S.noCoeff uk nok
  subst X I K
  exact ⟨A,J,e⟩

theorem extractaj_a (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v a)
    (nox : ¬S.Uses v x) (noi : ¬S.Uses v i) (nok : ¬S.Uses v k) :
    ∃ A J, v=(word5 a x i j k A 0 0 J 0) ∧ 1≤A := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.ha.1 (by omega : a=v-(v-a)))) nox
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.ha.1 (by omega : a=v-(v-a)))) noi
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.ha.1 (by omega : a=v-(v-a)))) nok
  subst X I K
  refine ⟨A+1,J,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractaj_j (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v j)
    (nox : ¬S.Uses v x) (noi : ¬S.Uses v i) (nok : ¬S.Uses v k) :
    ∃ A J, v=(word5 a x i j k A 0 0 J 0) ∧ 1≤J := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.hj.1 (by omega : j=v-(v-j)))) nox
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.hj.1 (by omega : j=v-(v-j)))) noi
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.hj.1 (by omega : j=v-(v-j)))) nok
  subst X I K
  refine ⟨A,J+1,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractajk_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (nox : ¬S.Uses v x) (noi : ¬S.Uses v i) :
    ∃ A J K, v=(word5 a x i j k A 0 0 J K) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff ux nox
  have hi := S.noCoeff ui noi
  subst X I
  exact ⟨A,J,K,e⟩

theorem extractajk_a (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v a)
    (nox : ¬S.Uses v x) (noi : ¬S.Uses v i) :
    ∃ A J K, v=(word5 a x i j k A 0 0 J K) ∧ 1≤A := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.ha.1 (by omega : a=v-(v-a)))) nox
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.ha.1 (by omega : a=v-(v-a)))) noi
  subst X I
  refine ⟨A+1,J,K,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractajk_j (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v j)
    (nox : ¬S.Uses v x) (noi : ¬S.Uses v i) :
    ∃ A J K, v=(word5 a x i j k A 0 0 J K) ∧ 1≤J := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.hj.1 (by omega : j=v-(v-j)))) nox
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.hj.1 (by omega : j=v-(v-j)))) noi
  subst X I
  refine ⟨A,J+1,K,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractajk_k (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v k)
    (nox : ¬S.Uses v x) (noi : ¬S.Uses v i) :
    ∃ A J K, v=(word5 a x i j k A 0 0 J K) ∧ 1≤K := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.hk.1 (by omega : k=v-(v-k)))) nox
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.hk.1 (by omega : k=v-(v-k)))) noi
  subst X I
  refine ⟨A,J,K+1,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractak_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (nox : ¬S.Uses v x) (noi : ¬S.Uses v i) (noj : ¬S.Uses v j) :
    ∃ A K, v=(word5 a x i j k A 0 0 0 K) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff ux nox
  have hi := S.noCoeff ui noi
  have hj := S.noCoeff uj noj
  subst X I J
  exact ⟨A,K,e⟩

theorem extractak_a (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v a)
    (nox : ¬S.Uses v x) (noi : ¬S.Uses v i) (noj : ¬S.Uses v j) :
    ∃ A K, v=(word5 a x i j k A 0 0 0 K) ∧ 1≤A := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.ha.1 (by omega : a=v-(v-a)))) nox
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.ha.1 (by omega : a=v-(v-a)))) noi
  have hj := S.noCoeff (fun p => S.usesMore (uj p) (S.via g.ha.1 (by omega : a=v-(v-a)))) noj
  subst X I J
  refine ⟨A+1,K,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractak_k (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v k)
    (nox : ¬S.Uses v x) (noi : ¬S.Uses v i) (noj : ¬S.Uses v j) :
    ∃ A K, v=(word5 a x i j k A 0 0 0 K) ∧ 1≤K := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.hk.1 (by omega : k=v-(v-k)))) nox
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.hk.1 (by omega : k=v-(v-k)))) noi
  have hj := S.noCoeff (fun p => S.usesMore (uj p) (S.via g.hk.1 (by omega : k=v-(v-k)))) noj
  subst X I J
  refine ⟨A,K+1,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractax_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noi : ¬S.Uses v i) (noj : ¬S.Uses v j) (nok : ¬S.Uses v k) :
    ∃ A X, v=(word5 a x i j k A X 0 0 0) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hi := S.noCoeff ui noi
  have hj := S.noCoeff uj noj
  have hk := S.noCoeff uk nok
  subst I J K
  exact ⟨A,X,e⟩

theorem extractax_a (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v a)
    (noi : ¬S.Uses v i) (noj : ¬S.Uses v j) (nok : ¬S.Uses v k) :
    ∃ A X, v=(word5 a x i j k A X 0 0 0) ∧ 1≤A := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.ha.1 (by omega : a=v-(v-a)))) noi
  have hj := S.noCoeff (fun p => S.usesMore (uj p) (S.via g.ha.1 (by omega : a=v-(v-a)))) noj
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.ha.1 (by omega : a=v-(v-a)))) nok
  subst I J K
  refine ⟨A+1,X,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractax_x (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v x)
    (noi : ¬S.Uses v i) (noj : ¬S.Uses v j) (nok : ¬S.Uses v k) :
    ∃ A X, v=(word5 a x i j k A X 0 0 0) ∧ 1≤X := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.hx.1 (by omega : x=v-(v-x)))) noi
  have hj := S.noCoeff (fun p => S.usesMore (uj p) (S.via g.hx.1 (by omega : x=v-(v-x)))) noj
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.hx.1 (by omega : x=v-(v-x)))) nok
  subst I J K
  refine ⟨A,X+1,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractaxi_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noj : ¬S.Uses v j) (nok : ¬S.Uses v k) :
    ∃ A X I, v=(word5 a x i j k A X I 0 0) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hj := S.noCoeff uj noj
  have hk := S.noCoeff uk nok
  subst J K
  exact ⟨A,X,I,e⟩

theorem extractaxi_i (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v i)
    (noj : ¬S.Uses v j) (nok : ¬S.Uses v k) :
    ∃ A X I, v=(word5 a x i j k A X I 0 0) ∧ 1≤I := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hj := S.noCoeff (fun p => S.usesMore (uj p) (S.via g.hi.1 (by omega : i=v-(v-i)))) noj
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.hi.1 (by omega : i=v-(v-i)))) nok
  subst J K
  refine ⟨A,X,I+1,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractaxi_x (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v x)
    (noj : ¬S.Uses v j) (nok : ¬S.Uses v k) :
    ∃ A X I, v=(word5 a x i j k A X I 0 0) ∧ 1≤X := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hj := S.noCoeff (fun p => S.usesMore (uj p) (S.via g.hx.1 (by omega : x=v-(v-x)))) noj
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.hx.1 (by omega : x=v-(v-x)))) nok
  subst J K
  refine ⟨A,X+1,I,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractaxij_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (nok : ¬S.Uses v k) :
    ∃ A X I J, v=(word5 a x i j k A X I J 0) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hk := S.noCoeff uk nok
  subst K
  exact ⟨A,X,I,J,e⟩

theorem extractaxik_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noj : ¬S.Uses v j) :
    ∃ A X I K, v=(word5 a x i j k A X I 0 K) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hj := S.noCoeff uj noj
  subst J
  exact ⟨A,X,I,K,e⟩

theorem extractaxj_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noi : ¬S.Uses v i) (nok : ¬S.Uses v k) :
    ∃ A X J, v=(word5 a x i j k A X 0 J 0) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hi := S.noCoeff ui noi
  have hk := S.noCoeff uk nok
  subst I K
  exact ⟨A,X,J,e⟩

theorem extractaxj_a (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v a)
    (noi : ¬S.Uses v i) (nok : ¬S.Uses v k) :
    ∃ A X J, v=(word5 a x i j k A X 0 J 0) ∧ 1≤A := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.ha.1 (by omega : a=v-(v-a)))) noi
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.ha.1 (by omega : a=v-(v-a)))) nok
  subst I K
  refine ⟨A+1,X,J,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractaxj_x (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v x)
    (noi : ¬S.Uses v i) (nok : ¬S.Uses v k) :
    ∃ A X J, v=(word5 a x i j k A X 0 J 0) ∧ 1≤X := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.hx.1 (by omega : x=v-(v-x)))) noi
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.hx.1 (by omega : x=v-(v-x)))) nok
  subst I K
  refine ⟨A,X+1,J,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractaxjk_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noi : ¬S.Uses v i) :
    ∃ A X J K, v=(word5 a x i j k A X 0 J K) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hi := S.noCoeff ui noi
  subst I
  exact ⟨A,X,J,K,e⟩

theorem extractaxjk_j (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v j)
    (noi : ¬S.Uses v i) :
    ∃ A X J K, v=(word5 a x i j k A X 0 J K) ∧ 1≤J := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.hj.1 (by omega : j=v-(v-j)))) noi
  subst I
  refine ⟨A,X,J+1,K,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractaxjk_k (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v k)
    (noi : ¬S.Uses v i) :
    ∃ A X J K, v=(word5 a x i j k A X 0 J K) ∧ 1≤K := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.hk.1 (by omega : k=v-(v-k)))) noi
  subst I
  refine ⟨A,X,J,K+1,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractaxjk_x (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v x)
    (noi : ¬S.Uses v i) :
    ∃ A X J K, v=(word5 a x i j k A X 0 J K) ∧ 1≤X := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hi := S.noCoeff (fun p => S.usesMore (ui p) (S.via g.hx.1 (by omega : x=v-(v-x)))) noi
  subst I
  refine ⟨A,X+1,J,K,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractaxk_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noi : ¬S.Uses v i) (noj : ¬S.Uses v j) :
    ∃ A X K, v=(word5 a x i j k A X 0 0 K) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have hi := S.noCoeff ui noi
  have hj := S.noCoeff uj noj
  subst I J
  exact ⟨A,X,K,e⟩

theorem extractij_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noa : ¬S.Uses v a) (nox : ¬S.Uses v x) (nok : ¬S.Uses v k) :
    ∃ I J, v=(word5 a x i j k 0 0 I J 0) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff ua noa
  have hx := S.noCoeff ux nox
  have hk := S.noCoeff uk nok
  subst A X K
  exact ⟨I,J,e⟩

theorem extractij_i (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v i)
    (noa : ¬S.Uses v a) (nox : ¬S.Uses v x) (nok : ¬S.Uses v k) :
    ∃ I J, v=(word5 a x i j k 0 0 I J 0) ∧ 1≤I := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff (fun p => S.usesMore (ua p) (S.via g.hi.1 (by omega : i=v-(v-i)))) noa
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.hi.1 (by omega : i=v-(v-i)))) nox
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.hi.1 (by omega : i=v-(v-i)))) nok
  subst A X K
  refine ⟨I+1,J,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractij_j (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v j)
    (noa : ¬S.Uses v a) (nox : ¬S.Uses v x) (nok : ¬S.Uses v k) :
    ∃ I J, v=(word5 a x i j k 0 0 I J 0) ∧ 1≤J := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff (fun p => S.usesMore (ua p) (S.via g.hj.1 (by omega : j=v-(v-j)))) noa
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.hj.1 (by omega : j=v-(v-j)))) nox
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.hj.1 (by omega : j=v-(v-j)))) nok
  subst A X K
  refine ⟨I,J+1,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractijk_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noa : ¬S.Uses v a) (nox : ¬S.Uses v x) :
    ∃ I J K, v=(word5 a x i j k 0 0 I J K) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff ua noa
  have hx := S.noCoeff ux nox
  subst A X
  exact ⟨I,J,K,e⟩

theorem extractijk_i (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v i)
    (noa : ¬S.Uses v a) (nox : ¬S.Uses v x) :
    ∃ I J K, v=(word5 a x i j k 0 0 I J K) ∧ 1≤I := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff (fun p => S.usesMore (ua p) (S.via g.hi.1 (by omega : i=v-(v-i)))) noa
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.hi.1 (by omega : i=v-(v-i)))) nox
  subst A X
  refine ⟨I+1,J,K,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractijk_j (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v j)
    (noa : ¬S.Uses v a) (nox : ¬S.Uses v x) :
    ∃ I J K, v=(word5 a x i j k 0 0 I J K) ∧ 1≤J := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff (fun p => S.usesMore (ua p) (S.via g.hj.1 (by omega : j=v-(v-j)))) noa
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.hj.1 (by omega : j=v-(v-j)))) nox
  subst A X
  refine ⟨I,J+1,K,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractijk_k (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v k)
    (noa : ¬S.Uses v a) (nox : ¬S.Uses v x) :
    ∃ I J K, v=(word5 a x i j k 0 0 I J K) ∧ 1≤K := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff (fun p => S.usesMore (ua p) (S.via g.hk.1 (by omega : k=v-(v-k)))) noa
  have hx := S.noCoeff (fun p => S.usesMore (ux p) (S.via g.hk.1 (by omega : k=v-(v-k)))) nox
  subst A X
  refine ⟨I,J,K+1,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractik_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noa : ¬S.Uses v a) (nox : ¬S.Uses v x) (noj : ¬S.Uses v j) :
    ∃ I K, v=(word5 a x i j k 0 0 I 0 K) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff ua noa
  have hx := S.noCoeff ux nox
  have hj := S.noCoeff uj noj
  subst A X J
  exact ⟨I,K,e⟩

theorem extractjk_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noa : ¬S.Uses v a) (nox : ¬S.Uses v x) (noi : ¬S.Uses v i) :
    ∃ J K, v=(word5 a x i j k 0 0 0 J K) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff ua noa
  have hx := S.noCoeff ux nox
  have hi := S.noCoeff ui noi
  subst A X I
  exact ⟨J,K,e⟩

theorem extractxi_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noa : ¬S.Uses v a) (noj : ¬S.Uses v j) (nok : ¬S.Uses v k) :
    ∃ X I, v=(word5 a x i j k 0 X I 0 0) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff ua noa
  have hj := S.noCoeff uj noj
  have hk := S.noCoeff uk nok
  subst A J K
  exact ⟨X,I,e⟩

theorem extractxij_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noa : ¬S.Uses v a) (nok : ¬S.Uses v k) :
    ∃ X I J, v=(word5 a x i j k 0 X I J 0) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff ua noa
  have hk := S.noCoeff uk nok
  subst A K
  exact ⟨X,I,J,e⟩

theorem extractxij_j (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v j)
    (noa : ¬S.Uses v a) (nok : ¬S.Uses v k) :
    ∃ X I J, v=(word5 a x i j k 0 X I J 0) ∧ 1≤J := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff (fun p => S.usesMore (ua p) (S.via g.hj.1 (by omega : j=v-(v-j)))) noa
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.hj.1 (by omega : j=v-(v-j)))) nok
  subst A K
  refine ⟨X,I,J+1,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractxij_x (g : S.Frame a x i j k) {v : Int}
    (w : S.Uses v x)
    (noa : ¬S.Uses v a) (nok : ¬S.Uses v k) :
    ∃ X I J, v=(word5 a x i j k 0 X I J 0) ∧ 1≤X := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff (fun p => S.usesMore (ua p) (S.via g.hx.1 (by omega : x=v-(v-x)))) noa
  have hk := S.noCoeff (fun p => S.usesMore (uk p) (S.via g.hx.1 (by omega : x=v-(v-x)))) nok
  subst A K
  refine ⟨X+1,I,J,?_,by omega⟩
  simp only [word5,nextMult,zeroMult] at e ⊢
  omega

theorem extractxijk_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noa : ¬S.Uses v a) :
    ∃ X I J K, v=(word5 a x i j k 0 X I J K) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff ua noa
  subst A
  exact ⟨X,I,J,K,e⟩

theorem extractxik_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noa : ¬S.Uses v a) (noj : ¬S.Uses v j) :
    ∃ X I K, v=(word5 a x i j k 0 X I 0 K) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff ua noa
  have hj := S.noCoeff uj noj
  subst A J
  exact ⟨X,I,K,e⟩

theorem extractxj_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noa : ¬S.Uses v a) (noi : ¬S.Uses v i) (nok : ¬S.Uses v k) :
    ∃ X J, v=(word5 a x i j k 0 X 0 J 0) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff ua noa
  have hi := S.noCoeff ui noi
  have hk := S.noCoeff uk nok
  subst A I K
  exact ⟨X,J,e⟩

theorem extractxjk_ (g : S.Frame a x i j k) {v : Int}
    (w : S.mem v)
    (noa : ¬S.Uses v a) (noi : ¬S.Uses v i) :
    ∃ X J K, v=(word5 a x i j k 0 X 0 J K) := by
  obtain ⟨A,X,I,J,K,e⟩ := S.factor5 g w
  obtain ⟨ua,ux,ui,uj,uk⟩ := S.wordUses g e
  have ha := S.noCoeff ua noa
  have hi := S.noCoeff ui noi
  subst A I
  exact ⟨X,J,K,e⟩

theorem dota {p : Int} {X I J K : Nat}
    (e : p+a=(word5 a x i j k 0 X I J K)) :
    dot a x i j k ⟨-1,X,I,J,K⟩=p := by
  simp only [word5,dot,zeroMult,← multValue,Int.zero_mul,Int.neg_mul,Int.one_mul] at e ⊢
  omega

theorem dotx {p : Int} {A I J K : Nat}
    (e : p+x=(word5 a x i j k A 0 I J K)) :
    dot a x i j k ⟨A,-1,I,J,K⟩=p := by
  simp only [word5,dot,zeroMult,← multValue,Int.zero_mul,Int.neg_mul,Int.one_mul] at e ⊢
  omega

theorem doti {p : Int} {A X J K : Nat}
    (e : p+i=(word5 a x i j k A X 0 J K)) :
    dot a x i j k ⟨A,X,-1,J,K⟩=p := by
  simp only [word5,dot,zeroMult,← multValue,Int.zero_mul,Int.neg_mul,Int.one_mul] at e ⊢
  omega

theorem dotj {p : Int} {A X I K : Nat}
    (e : p+j=(word5 a x i j k A X I 0 K)) :
    dot a x i j k ⟨A,X,I,-1,K⟩=p := by
  simp only [word5,dot,zeroMult,← multValue,Int.zero_mul,Int.neg_mul,Int.one_mul] at e ⊢
  omega

theorem dotk {p : Int} {A X I J : Nat}
    (e : p+k=(word5 a x i j k A X I J 0)) :
    dot a x i j k ⟨A,X,I,J,-1⟩=p := by
  simp only [word5,dot,zeroMult,← multValue,Int.zero_mul,Int.neg_mul,Int.one_mul] at e ⊢
  omega

end P20.NS
