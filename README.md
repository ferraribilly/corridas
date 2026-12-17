# Corridas pelo WhatsApp

Sistema de corrida pelo WhatsApp: passageiro pede com embarque, paradas e
destino, vê distância e valor, escolhe a forma de pagamento e envia a
mensagem pronta no WhatsApp do motorista. O motorista gerencia tudo no
painel do motorista: corridas, Pix próprio com QR Code na tela do passageiro, Mercado
Pago, Google Maps, espera, cancelamento e relatório com lucro.

## Telas

- `/` — **tela de escolha** ao abrir: **Passageiro** ou **Motorista**,
  com botão **Baixar app** (PWA). O QR Code do carro abre direto no
  passageiro (`/?entrar=passageiro`).
- Passageiro (profissional, tipo app de corrida, sem nada do motorista
  na tela dele): **primeiro acesso pede o registro** (nome, WhatsApp e
  pagamento preferido, salvos no aparelho — sem registro não chama
  corrida), depois mapa no topo com pill da placa, **Passo 1 · Trajeto** (embarque,
  paradas, destino, distância calculando sozinha) → **Passo 2 ·
  Confirmar** (rota, veículo, tarifa detalhada, pagamento, identidade
  salva uma vez e prévia da mensagem) → **corrida ativa** (espera com
  cronômetro, QR Pix, cancelar) e **perfil + histórico**
- `/motorista/registro` — **primeira vez**: registro do motorista com
  nome, CPF (vira o login), WhatsApp, senha, **dados do carro** (modelo,
  placa, cor, ano) e **foto do veículo** (com prévia). A senha fica
  guardada só como hash, nunca em texto puro.
- `/motorista/login` — login do motorista (**CPF + senha**), com botão
  visível **Não tenho cadastro — Registrar**. Na tela de registro tem o
  botão **Já tenho cadastro**.
- `/motorista_admin` — painel do motorista (**exige login**): menu em
  lista de cards grandes, cada card abre **só a sua tela** —
  **Corridas** (abas solicitadas/finalizadas/canceladas + relatório
  financeiro com período Hoje/7 dias/30 dias/Tudo e CSV),
  **Consumo e gasto do veículo** (km/litro e combustível, só aqui),
  **Tarifas** (preço por km, bandeirada, espera e cancelamento, card
  próprio),
  **Preço dinâmico** (acréscimo automático por horário de pico),
  **Pagamentos** (Pix com QR de conferência sem valor + Mercado Pago),
  **Google Maps** (chave, status, consumo do mês, vídeo e passo a passo),
  **Carnê-Leão 🦁** (controle do mês para o contador), **Vídeo da
  entrega** (Cloudinary ou WhatsApp), **Segurança do passageiro**
  (exigir documento frente/verso ou termo de responsabilidade), **QR Code do
  carro** (arte preto/amarelo pronta para imprimir e colar no banco de
  trás; baixar PNG ou PDF) e **Dados do veículo** (só modelo, placa,
  cor, ano, fotos, nome, WhatsApp e CPF do motorista — sem tarifas,
  sem espera/cancelamento e sem combustível/consumo)

> 🔒 O painel exige login depois do registro. Passageiro continua sem
> login de motorista e sem ver nada do motorista na tela dele. Esqueceu a senha? Apague o campo
> `senha_hash` de `motorista` na coleção `configuracao` do MongoDB
> (ou no `config_store.json`, se estiver no modo local) e
> registre de novo (as corridas não se perdem).

## Instalar e rodar

```bash
python -m venv .venv
# Windows: .venv\Scripts\activate   |   Linux/Mac: source .venv/bin/activate
pip install -r requirements.txt
cp .env.example .env   # preencha o .env
python app.py
```

Abra `http://localhost:5000` (tela de escolha Passageiro/Motorista) e
`http://localhost:5000/motorista_admin` (motorista).

Em produção (Render etc.), use gunicorn e **debug desligado** (já é o
padrão; `FLASK_DEBUG=1` só para teste local):

```bash
gunicorn app:app --bind 0.0.0.0:$PORT
```

GPS e localização compartilhada exigem **HTTPS** fora do localhost.

## Baixar app (PWA)

Um app só, preto/amarelo: `manifest.json` + service worker (`/sw.js`) +
ícones. Na tela de escolha tem o botão **Baixar app**: quando o
navegador oferece a instalação, o toque instala direto; se não
oferecer, a tela orienta pelos três pontinhos do navegador
(Instalar app / Adicionar à tela inicial). Instalação de verdade só
com **HTTPS** (o ngrok já é HTTPS, então deve oferecer; em
`http://localhost` também funciona para testar). No iPhone é pelo
Safari: Compartilhar → Adicionar à Tela de Início.

## MongoDB (produção) — onde cada dado salva

Com `MONGO_URI` preenchido (no `.env` ao lado do `app.py` ou nas
variáveis de ambiente do Render), **tudo salva no MongoDB, nada em
JSON**:

| Coleção | O que guarda |
|---|---|
| `configuracao` | registro/login do motorista, tarifas, Pix, Mercado Pago, Google, Cloudinary, alertas (documento `id: "principal"`) |
| `corridas` | corridas/entregas, pagamento, espera, cancelamento e avaliação |
| `passageiros` | registro do passageiro (nome/WhatsApp/documento) |
| `transacoes_mp` | transações aprovadas sincronizadas do Mercado Pago |
| `google_consumo` / `cloudinary_consumo` | contadores internos de consumo |

- **Nome do banco:** `MONGO_DB` se preenchido; senão o banco escrito na
  própria URI (`mongodb+srv://.../meubanco?...`); senão
  `corridas_whatsapp`. Confira no Atlas (Browse Collections) nesse
  banco — é lá que os dados caem.
- `MONGODB_URI` e `MONGO_URL` também são aceitos como apelido de
  `MONGO_URI`.
- **Conferir onde está salvando:** abra `/api/status-banco` no navegador
  (mostra tipo, banco e coleções, sem segredo) ou veja o rodapé do
  painel do motorista e o log do servidor (`[mongo] conectado: banco
  '...'`).
- Se `MONGO_URI` estiver preenchido mas o Mongo **não conectar**
  (senha errada, IP não liberado no Atlas etc.), o sistema responde
  **erro 503 claro e NÃO salva em JSON fingindo que salvou**. Corrija a
  URI/acesso de rede no Atlas e reinicie.
- Dados reais que já estavam nos JSON locais sobem sozinhos para o
  Mongo na primeira conexão (migração única, só em coleção vazia).
- Sem `MONGO_URI`, roda em **modo local de demonstração**: dados em
  arquivos JSON no servidor, com aviso no painel. Não use o modo local
  com cliente de verdade (em hospedagem sem disco persistente, some no
  redeploy).

**Nunca envie o `.env` preenchido para ninguém** — ele guarda suas
chaves/tokens. Na tela, tokens aparecem mascarados.

## Produção no Render

1. **Build command:** `pip install -r requirements.txt`
2. **Start command:** `gunicorn app:app --bind 0.0.0.0:$PORT`
3. **Variáveis de ambiente** (Environment no painel do Render, ou `.env`
   ao lado do `app.py`): `MONGO_URI`, `MONGO_DB` (opcional),
   `SECRET_KEY` (fixa, para a sessão do motorista não cair a cada
   deploy), `CORRIDAS_BASE_URL=https://seu-sistema.onrender.com`,
   `FLASK_DEBUG` vazio/0, e as opcionais do `.env.example`
   (Google/Cloudinary/loja/cron).
4. No **Atlas**: libere o acesso de rede (Network Access) para o
   servidor e confira o banco/coleções da tabela acima.
5. Depois do deploy, abra `/api/status-banco`: tem que mostrar
   `"tipo": "mongodb"` e o nome do seu banco.
6. HTTPS (o Render já entrega) é obrigatório para GPS, PWA e webhook.

## Google, redes sociais e IAs (SEO)

O sistema já entrega, sem cadastro adicional no código:

- `/sitemap.xml` — entrada do passageiro, registro/login do motorista e
  endereços públicos dos motoristas registrados pela placa.
- `/robots.txt` — libera as páginas públicas e bloqueia painel, API e
  dados privados; aponta para o sitemap.
- `/llms.txt` — resumo do sistema, para quem ele serve e como funciona,
  para buscadores e IAs entenderem sem acessar dados privados.
- Meta description, canonical, Open Graph e Twitter Card com imagem
  preto/amarela (`static/og-corridas.png`) para o link compartilhado no
  WhatsApp, Facebook, Instagram e outras redes mostrar título, texto e foto.
- Dados estruturados JSON-LD (`WebSite` + `WebApplication`) explicando
  que é um sistema de corrida/entrega pelo WhatsApp para passageiro e
  motorista, sem inventar endereço ou telefone.
- Painel do motorista e Carnê-Leão ficam `noindex,nofollow`.

Para as URLs absolutas saírem sempre no domínio definitivo, configure
`CORRIDAS_BASE_URL=https://corridas-dg3u.onrender.com` no Render
(`BASE_URL` também funciona). Depois do deploy, no Google Search Console,
envie `https://corridas-dg3u.onrender.com/sitemap.xml` em **Sitemaps**.

## Como funciona

1. Passageiro digita embarque (ou usa o GPS), até 4 paradas e destino.
   A distância calcula pelo endereço: **Google** se houver chave válida,
   senão **OpenStreetMap** (Nominatim + OSRM), com busca reforçada para
   endereço sem cidade/bairro.
2. Valor = bandeirada + km × preço/km. Pagamento: Dinheiro, Pix ou
   Mercado Pago (os dois últimos só aparecem ativos se configurados).
3. Nome/WhatsApp ficam salvos no aparelho (localStorage), campos somem
   depois; tem **Perfil** e **Histórico**.
4. Ao chamar, a corrida é salva e a mensagem do WhatsApp vai enxuta:
   nome, valor, **distância em km**, embarque, paradas/destino,
   forma de pagamento e o
   **Mapa da rota**. A corrida **não limpa** ao voltar do WhatsApp.
5. **Mapa dos dois lados** (Leaflet servido pelo próprio sistema, sem
   depender de CDN): passageiro vê o carro do motorista + traço azul da
   rota embarque→destino; o painel do motorista tem mapa em cada
   corrida ativa com o passageiro (🧍), o motorista (🚖), a rota azul e
   linha tracejada motorista→passageiro, marcadores atualizando. O GPS
   do passageiro é compartilhado durante a corrida (com permissão);
   se ele negar, o painel avisa que vale o endereço digitado.
   Motorista aceita → compartilha a localização automaticamente
   (passageiro vê o carro chegando, tempo diminuindo) → **Cheguei
   no local** inicia o tempo de espera (minutos grátis, depois taxa por
   minuto somando no valor) → embarcou, inicia.
6. **Pix próprio**: motorista configura a chave em Pagamentos, gera a
   cobrança na corrida e o **QR Code aparece grande na tela do
   passageiro** (valor + copia-e-cola). Passageiro só paga; **quem
   confirma o pagamento e finaliza é o motorista**.
7. **Cancelamento**: antes do aceite é grátis; passageiro cancelando
   depois do aceite paga a taxa (QR da taxa); motorista cancelando
   nunca cobra.
8. **Alertas sonoros + vibração** nos dois lados, com botão de som.
   Som só toca com a página aberta, depois de um toque (regra do
   navegador). Com o push ativado (abaixo), o aviso chega também
   com o app fechado.
9. **Relatório** organizado por corrida: faturamento bruto − taxa do
   Mercado Pago por método (Pix/crédito/débito) − comissão marketplace
   (5% editável) − gasto combustível ⛽ − outros gastos do veículo
   (óleo, manutenção) = **lucro**, com km, ticket médio, a
   receber e CSV legível com resumo.

## Google Maps

No card **Google Maps** do motorista tem o selo Ativo/Inativo, vídeo e
passo a passo para pegar a API, botão próprio para salvar a chave
(salvar o Google **não** exige o txt do Mercado Pago — cada painel salva
sozinho) e **Testar a chave**, que mostra a recusa do Google em
português (ex.: faturamento/billing não ativado no Google Cloud).
Sem chave válida, o sistema segue no OpenStreetMap.

## Mercado Pago

Em **Pagamentos**: botão **Autorização Mercado Pago**
(https://wfsvp.onrender.com/auth2/mercadopago) → autorize, baixe o
`.txt` e faça upload aqui. O sistema lê `access_token`, `public_key`,
`refresh_token`, `user_id` e expiração e mostra os campos mascarados.
Não envie esse arquivo para ninguém no WhatsApp.

No mesmo card ficam as **URLs para cadastrar no Mercado Pago**, já
preenchidas e editáveis (botões de copiar):

- Webhook (notificações): `https://wfsvp.onrender.com/checkout-trasparente/notificacoes`
- Direcionamento sucesso: `https://wfsvp.onrender.com/success`
- Direcionamento recusado: `https://wfsvp.onrender.com/recusado`

O passageiro que escolhe Mercado Pago paga **Pix ou cartão em parcela
única** na tela segura do Mercado Pago (Checkout Pro), com o device id
do aparelho dele enviado para antifraude. Passageiro e motorista têm
botão **Sair da conta**.

## Estrutura

```
app.py                  servidor Flask (rotas, Pix, relatório, Mongo/local)
templates/passageiro.html
templates/motorista_admin.html
templates/motorista_auth.html
templates/seo_meta.html      meta tags SEO/Open Graph/Twitter/JSON-LD
static/og-corridas.png       imagem 1200x630 de compartilhamento
config_store.json       configurações (começa limpo, sem chave/token)
.env.example            modelo das variáveis de ambiente
requirements.txt
```

## QR Code do carro (banco de trás)

No painel, card **QR Code do carro**: confira o **endereço público
definitivo** do sistema (ex.: `https://seu-sistema.onrender.com`),
toque em **Salvar endereço e gerar QR Code** e baixe a arte em PNG ou
PDF para imprimir e colar no banco de trás. O cliente escaneia e cai
direto na tela de pedir corrida. Se o endereço for temporário
(localhost, ngrok etc.), a tela avisa: **não imprima** com endereço
temporário, porque ele muda e o QR colado para de funcionar. Também dá
para fixar o endereço no `.env` com `CORRIDAS_BASE_URL`.

## Entrega com vídeo obrigatório
- No passo 1 o passageiro escolhe **Corrida** ou **É entrega**.
- Se for entrega, ele precisa gravar/enviar o **vídeo do que vai enviar**
  (até 2 minutos, máx. 50 MB, MP4/WebM/MOV/3GP) — sem vídeo não confirma.
- No painel do motorista a entrega aparece marcada **📦 ENTREGA** com o
  vídeo para assistir antes de aceitar. A mensagem do WhatsApp avisa que
  é entrega e que o vídeo está no painel.
- O vídeo fica em `uploads/entregas/` neste servidor. Em hospedagem sem
  disco persistente ele pode se perder num redeploy — use disco
  persistente ou volume para `uploads/`.

## Consumo do Google Maps (controle interno)

No card **Google Maps** tem o **consumo do mês**: contador interno das
chamadas que este sistema fez ao Google (**Geocoding** e **Directions/
rotas**), histórico diário, selo da API pelo **teste real da chave**
(Ativa/Inativa) e campos editáveis de **limite de chamadas no mês**,
**crédito grátis (US$)** e **custo estimado por chamada (US$)**, com
alerta em **80%** e **100%** do limite configurado.

> ⚠️ O contador é **controle interno**. O consumo oficial, o limite
> grátis e qualquer cobrança são os do **Google Cloud Console** —
> confira lá e preencha os campos com os valores de lá. **Places** não
> é chamado por este sistema e o mapa da tela é **OpenStreetMap**
> (Leaflet), por isso esses contadores ficam zerados.

## Vídeo da entrega: Cloudinary ou WhatsApp

No card **Vídeo da entrega** dá para configurar o **Cloudinary** com
**cloud name + upload preset unsigned** (também por
`CLOUDINARY_CLOUD_NAME` / `CLOUDINARY_UPLOAD_PRESET` no `.env`).
**Nunca coloque o `api_secret`** no sistema nem no navegador — o upload
é unsigned, direto do aparelho do cliente, e a URL do vídeo fica salva
na corrida para assistir no painel.

Sem Cloudinary configurado — ou se o upload falhar — a entrega **não
trava**: o cliente envia o vídeo **pelo WhatsApp** (anexa na conversa)
e a corrida fica marcada **“vídeo via WhatsApp”** no painel. O vídeo
continua **obrigatório** nos dois caminhos. (Upload de arquivo local
neste servidor continua aceito como terceira via.)

## Taxas do Mercado Pago por método + comissão marketplace

No relatório, em **Valores para o cálculo**, as taxas do Mercado Pago
são **separadas por método** — **Pix, cartão de crédito e cartão de
débito** — como **estimativas editáveis**: preencha com as taxas da
**sua conta** (o sistema não afirma taxa oficial fixa). Quando a
transação aprovada é sincronizada, o relatório usa a **taxa real**
(`fee_details`) que veio da API. Na corrida paga por Mercado Pago, o
motorista também pode marcar como o cliente pagou (Pix/crédito/débito)
ao confirmar e finalizar.

A **comissão marketplace** é de **5%** (editável), como serviço prestado,
e entra separada no relatório e no Carnê-Leão:
**bruto − taxa MP − comissão − combustível = lucro**.
**Ela só se aplica sobre recebimento pelo Mercado Pago.** Em **dinheiro**
e em **Pix pela chave própria do motorista**, a comissão é **zero** —
não se aplica.

## Sincronização diária das transações aprovadas

Em **Pagamentos → Sincronizar agora**, o sistema puxa da API do
Mercado Pago (com a credencial do motorista do upload `.txt`) só as
transações **aprovadas (`approved`)**, com paginação, e salva na
coleção **`transacoes_mp`** do MongoDB (ou `transacoes_mp_local.json`
sem Mongo), **sem duplicar** (upsert pelo id da transação): id, data,
valor bruto, taxa MP, líquido, método (Pix/crédito/débito), status e
referência `corrida-<id>` vinculada quando houver. Sem credencial, a
tela avisa e nada quebra.

Para puxar **todo dia sozinho**, escolha uma rotina:

```bash
# 1) Comando (cron do servidor / Render Cron Job), 1x por dia:
python app.py sincronizar-mp

# 2) Ou HTTP agendado, com CRON_SECRET no .env:
curl -X POST https://SEU-SISTEMA/api/cron/sincronizar-mp \
  -H "X-Cron-Secret: SEU-CRON-SECRET"
```

Exemplo de crontab (todo dia às 23:50):

```cron
50 23 * * * cd /caminho/corridas_flask && python app.py sincronizar-mp
```

## Carnê-Leão 🦁 (controle para conferência)

Card próprio no painel do motorista: filtro **mês/ano**, receitas por
método (**Pix, dinheiro, crédito, débito**), taxas do Mercado Pago,
**comissão marketplace**, combustível, líquido, lista das **transações
aprovadas sincronizadas** do período e download em **CSV**, **PDF** ou
página **HTML imprimível**, organizado para conferência.

> 🦁 **Honestidade fiscal:** isto é um **controle/relatório para
> conferência**, não um documento “perfeito para o governo”. Confira
> os valores **com seu contador** antes de declarar ou pagar imposto.
> O sistema **não calcula alíquota nem imposto automaticamente**,
> porque isso depende dos seus dados fiscais completos e da sua
> atividade.


## Segurança do passageiro (documento de identificação)

No painel, card **Segurança do passageiro**: o motorista escolhe **exigir
documento de identificação** do passageiro para a segurança dele, ou
**não exigir**. Se não exigir, ele marca o **termo de responsabilidade**
(a responsabilidade é dele) e o aceite fica registrado com data e nome.

Se exigir, no **registro do passageiro** aparecem os uploads da **frente**
e do **verso** do documento. O envio é **só pelo Cloudinary** (configure
no card Vídeo da entrega) — **documento nunca vai por WhatsApp**, por
medidas de segurança. **Sem Cloudinary configurado, o cadastro do
passageiro prossegue** com o documento **pendente** e o motorista recebe
**alerta registrado no painel** para configurar o Cloudinary. Com
Cloudinary ativo, frente e verso são obrigatórios. O documento fica
visível **só para o motorista logado**, na corrida do passageiro; não
volta para a tela pública nem para o histórico.

## Cloudinary: upload do .txt, consumo pela API e compra (R$ 25,00 fixos)

No card **Vídeo da entrega**:

- **Upload do .txt do Cloudinary**: o motorista sobe o arquivo com
  `cloud_name`, `upload_preset` (unsigned), `api_key` (guardada
  **mascarada**) e `api_secret` (**só no servidor**, para a API de
  consumo; nunca aparece na tela nem vai ao navegador). Também dá para
  configurar `CLOUDINARY_API_KEY` / `CLOUDINARY_API_SECRET` no `.env`.
- **Consumo e limite do Cloudinary vêm da própria API** (usage API da
  conta): plano, créditos/transformações/banda/armazenamento e % do
  limite são puxados da conta. **O motorista não configura limite** —
  o Cloudinary é diferente do Google (esse continua com controle
  configurável no painel dele). Sem api_key/api_secret no servidor, o
  painel mostra o contador interno/estimado de uploads do sistema e
  avisa que o oficial vem da API/conta.
- **Alertas para configurar**: cadastro com documento pendente ou entrega
  sem Cloudinary gera alerta visível no menu e neste card, registrado até
  configurar o Cloudinary ou marcar como resolvido.
- **Comprar credencial Cloudinary — R$ 25,00 fixos**: botão para o
  motorista que não sabe configurar comprar o **serviço por fora**. O
  preço é **fixo, sem campo editável no painel**. Abre o **WhatsApp de
  compra** (contato/mensagem editáveis) ou, com `ACCESS_TOKEN_LOJA` no
  `.env` do servidor, o **checkout da loja de R$ 25,00**. O
  **access_token_loja fica só no `.env`**, nunca no zip, no banco ou na
  tela (o painel mostra só se está configurado, mascarado).

## Avaliação e endereço que não trava

- Depois que o motorista finaliza, o passageiro pode avaliar com 1 a 5
  estrelas e comentário opcional (uma avaliação por corrida; dá para
  pular). O motorista vê a média, o total e a avaliação em cada corrida
  no painel.
- Antes de enviar, o passageiro confirma: "Está correto o endereço e
  número?" (embarque, paradas e destino como digitados).
- Se a geolocalização/APIs de endereço falharem ou o endereço não for
  encontrado, a corrida vai mesmo assim com o endereço digitado:
  distância e valor ficam marcados "a confirmar". Nesse caso o
  **motorista envia no card da corrida o valor que vai cobrar** e o
  **passageiro confirma na tela dele** (pode recusar e pedir outro).
  **Sem valor definido e confirmado, não se cobra**: gerar Pix,
  Mercado Pago e confirmar pagamento/finalizar ficam bloqueados no
  servidor e nas telas ("aguardando motorista enviar o valor").

## Preço dinâmico (horário de pico)

- Card **Preço dinâmico** no painel do motorista (sem mapa novo na tela
  dele): o motorista cadastra **faixas de horário de pico** — dias da
  semana, hora de início e fim e acréscimo em **R$ fixo ou %** sobre o
  valor — e liga/desliga cada faixa e o dinâmico geral.
- **Automático**: na hora da corrida (fuso de Brasília), se cair numa
  faixa ativa, o acréscimo entra no valor. O passageiro vê o selo
  **⚡ Preço dinâmico +R$ X** antes de pedir (tela do trajeto e
  confirmação, com o acréscimo separado na tarifa), e a mensagem do
  WhatsApp leva a linha do dinâmico. Fora do pico, nada muda.
- Faixa **cruzando a meia-noite** funciona: ex. 22:00 às 02:00 vale da
  noite do dia marcado até a madrugada do dia seguinte. Se duas faixas
  valerem ao mesmo tempo, vale a de **maior acréscimo** (não soma).
- O acréscimo fica **congelado na corrida** (valor base, dinâmico e a
  faixa que valeu) e aparece separado no painel, no relatório
  financeiro, no CSV e no Carnê-Leão ("do qual preço dinâmico").
- Vem **desligado e sem nenhuma faixa**: só funciona depois que o
  motorista cadastrar os horários e ligar.

## Consumo, outros gastos, fotos, pagamento no final e push

- **Card Consumo e gasto do veículo** (logo abaixo de Corridas):
  km/litro, preço do combustível e **Outros gastos (opcional)** —
  descrição, valor e data (óleo 🛢, manutenção, pneu). Entra no gasto
  do veículo, no relatório (linha **− Gasto combustível ⛽** e
  **− Outros gastos do veículo**) e no Carnê-Leão, pela data lançada.
- **Preço dinâmico só no card Preço dinâmico**: quem coloca as faixas
  é o motorista; vem **desligado e sem faixa pronta**. Nada de
  dinâmico dentro de Dados do veículo.
- **Foto de perfil dos dois**: motorista (registro e Dados do veículo)
  e passageiro (registro e perfil). O passageiro vê a foto do
  motorista na corrida ativa; o motorista vê a foto do passageiro no
  card da corrida — segurança pros dois lados.
- **Todas as imagens e vídeos no Cloudinary** quando configurado
  (foto do veículo, fotos de perfil, documento, vídeo da entrega).
  Sem Cloudinary: foto/vídeo salvam no servidor com aviso na tela e
  vídeo da entrega pode ir pelo WhatsApp; **documento nunca** vai por
  WhatsApp.
- **Forma de pagamento na hora ou no final**: além da preferida do
  registro, o passageiro escolhe na confirmação e pode **trocar na
  tela da corrida ativa, antes de pagar** (trocar apaga QR/checkout
  gerado da forma anterior).
- **Localização do motorista já ativada** ao abrir o painel (com a
  permissão do navegador; se negada, o card da corrida avisa para
  liberar). Dá para parar manualmente no card da corrida.
- **Notificação push (PWA) pros dois** — Web Push com VAPID:
  motorista recebe corrida nova com **foto e dados do passageiro** e,
  tocando no aviso, abre direto no **card Corridas**; passageiro
  recebe aceite, chegada, Pix gerado, finalização e cancelamento.
  Ativar no botão **Ativar notificações** (menu do motorista / perfil
  do passageiro). Sem preencher nada, as chaves VAPID são geradas e
  guardadas em `.vapid.json` no servidor (fora do zip); em produção
  com mais de uma instância, gere com `python app.py gerar-vapid` e
  ponha `VAPID_PUBLIC_KEY`/`VAPID_PRIVATE_KEY`/`VAPID_SUBJECT` no
  `.env`/painel. Limitações honestas: exige HTTPS, permissão do
  usuário e, no **iPhone, o app instalado** na tela de início
  (Safari → Compartilhar → Adicionar à Tela de Início); sem push,
  som + vibração + polling com a página aberta continuam valendo.
- **Contratar motorista (até 3)**: card próprio no menu. O principal
  define sua % por corrida, gera **link de convite** (vale uma vez) e
  manda para o contratado fazer registro/login. Cada motorista tem seu
  endereço pela placa — ex. `https://corridas-dg3u.onrender.com/ABC333`
  — e o QR do carro já aponta para ele. **Isolamento no servidor**:
  cada login só vê as próprias corridas, config, relatório e dinheiro;
  contratado não vê outro contratado nem o principal. Se um contratado
  contratar outros, vira principal só daqueles. O principal acompanha
  corridas e **faturamento dos contratados em tempo real** no card.
  **Cobrança diária automática** da comissão de cada contratado, com
  todas as corridas do dia (fecha os dias passados sozinha; botão gera
  também hoje), e **serviço de 1% por motorista cadastrado** para o
  principal (3 contratados = 3%). Passageiro vê os **carrinhos online
  e passageiros em corrida no mapa**, com popup ao clicar; tocando em
  "Pedir corrida com este motorista" cai no endereço da placa dele.
- **Push corrigido**: as chaves VAPID agora ficam guardadas no
  **MongoDB** (no Render o disco é efêmero e o `.vapid.json` sumia a
  cada deploy, mudando a chave e matando as assinaturas antigas em
  silêncio — permissão dada e nada chegava). O app também detecta
  assinatura com chave velha e **reassina sozinho**. Card de
  notificações mostra se está **assinado de verdade no servidor** e
  tem botão **Testar notificação** pros dois lados. Depois de
  atualizar, abra o app uma vez e toque em Testar para confirmar.
